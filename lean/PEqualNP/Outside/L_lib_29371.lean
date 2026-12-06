import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29371_aux

def N : List (List ℕ) := [[11,12],[2,13],[3,14],[15,16],[5,6],[6,7],[7,17],[8,9],[9,10],[0,10],[0,18],[1,2,12],[1,2],[2,3],[3,4],[4,5,16],[4,5],[7,8],[0,1]]
abbrev Dom := ℕ → List ℕ

def needs (v : ℕ) : Bool := (N.getD v []).length < 3
def initial (v : ℕ) : List ℕ :=
  if needs v then (List.range 19).filter (fun w=>decide (w ≠ v ∧ w ∉ N.getD v [])) else [0]
def home (m v w : ℕ) : Bool := m.testBit v == m.testBit w
def good (m v w : ℕ) : Bool := (N.getD v []).any (home m v) || (needs v && home m v w)
def secure (d : Dom) (m ex : ℕ) : Bool :=
  m.testBit 3 && !(m.testBit 8) &&
    (List.range 19).all (fun v=>v == ex || (d v).all (good m v))

def fits (f : ℕ→ℕ) (d : Dom) := ∀v<19,f v∈d v
def solves (f : ℕ→ℕ) (m : ℕ) := m.testBit 3=true ∧ m.testBit 8=false ∧
  ∀v<19,good m v (f v)=true

def upd (d : Dom) (v : ℕ) (a : List ℕ) : Dom := fun j=>if j=v then a else d j
theorem updateFit {f : ℕ→ℕ} {d : Dom} (h : fits f d) (v : ℕ) (a : List ℕ)
    (one : v<19 → f v∈a) : fits f (upd d v a) := by
  intro j hj
  by_cases eq : j=v
  · subst j;simpa [upd] using one hj
  · simpa [upd,eq] using h j hj

theorem claim {f : ℕ→ℕ} {m ex : ℕ} {d : Dom} (h : fits f d) (s : secure d m ex=true)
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

abbrev Program := Array (ℕ × ℕ × ℕ × ℕ)
def word (p : Program) (i : ℕ) := p[i]?.getD (3,0,0,0)

def visit (p : Program) : ℕ → ℕ → Dom → Bool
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

theorem visitSound (p : Program) (k i : ℕ) (f : ℕ→ℕ) (d : Dom) (h : fits f d)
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

theorem certify (f : ℕ→ℕ) (h : fits f initial) : ∃m,solves f m := visitSound witness 82 0 f initial h pass
theorem choiceFit (M : List (List ℕ))
    (h : ∀ v : ℕ, v<19 →
      (∀w∈N.getD v [],w∈M.getD v []) ∧
      (∀w∈M.getD v [],w<19 ∧ w≠v) ∧ 3≤(M.getD v []).toFinset.card) :
    ∃f : ℕ→ℕ,fits f initial ∧ ∀v<19,needs v=true → f v∈M.getD v [] := by
  classical
  have chooseOne : ∀v : ℕ, ∃w : ℕ, (v<19 → w∈initial v) ∧
      (v<19 → needs v=true → w∈M.getD v []) := by
    intro v
    by_cases hv : v<19
    · obtain ⟨_,bound,count⟩:=h v hv
      by_cases need : needs v=true
      · have lt : (N.getD v []).length<3 := by simpa [needs] using need
        have old := (N.getD v []).toFinset_card_le
        have avail : ∃w∈M.getD v [],w∉N.getD v [] := by
          by_contra! bad
          have sub : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
            intro w hw
            exact List.mem_toFinset.mpr (bad w (List.mem_toFinset.mp hw))
          have le := Finset.card_le_card sub
          omega
        obtain ⟨w,hw,fresh⟩:=avail
        obtain ⟨small,ne⟩:=bound w hw
        refine ⟨w,fun _=>?_,fun _ _=>hw⟩
        unfold initial
        rw [if_pos need]
        exact List.mem_filter.mpr ⟨List.mem_range.mpr small,decide_eq_true ⟨ne,fresh⟩⟩
      · exact ⟨0,fun _=>by simp [initial,need],fun _ hn=>(need hn).elim⟩
    · exact ⟨0,fun hh=>(hv hh).elim,fun hh _=>(hv hh).elim⟩
  choose f hf using chooseOne
  exact ⟨f,fun v hv=>(hf v).1 hv,fun v hv=>(hf v).2 hv⟩

theorem paths (M : List (List ℕ)) (f : ℕ→ℕ) (m : ℕ)
    (h : ∀ v : ℕ, v<19 →
      (∀w∈N.getD v [],w∈M.getD v []) ∧
      (∀w∈M.getD v [],w<19 ∧ w≠v) ∧ 3≤(M.getD v []).toFinset.card)
    (hm : ∀v<19,needs v=true → f v∈M.getD v []) (sol : solves f m) :
    ∃p q : ℕ→ℕ,p 0=3 ∧ q 0=8 ∧
      (∀i : ℕ, p (i+1)∈M.getD (p i) [] ∧ q (i+1)∈M.getD (q i) []) ∧
      (∀i j : ℕ,p i≠q j) := by
  classical
  obtain ⟨h3,h8,win⟩:=sol
  have step : ∀v : Fin 19,∃w : Fin 19,w.val∈M.getD v.val [] ∧ m.testBit w.val=m.testBit v.val := by
    intro v
    obtain ⟨inc,bound,_⟩:=h v v.isLt
    have hg : ((N.getD v.val []).any (home m v.val)=true) ∨
        (needs v.val=true ∧ home m v.val (f v.val)=true) := by simpa [good] using win v v.isLt
    rcases hg with hg|⟨need,hg⟩
    · obtain ⟨z,hz,eq⟩:=List.any_eq_true.mp hg
      have hz' := inc z hz
      exact ⟨⟨z,(bound z hz').1⟩,hz',(show m.testBit v.val=m.testBit z from by simpa [home] using eq).symm⟩
    · have hz := hm v v.isLt need
      exact ⟨⟨f v,(bound _ hz).1⟩,hz,(show m.testBit v.val=m.testBit (f v) from by simpa [home] using hg).symm⟩
  choose succ hs using step
  let walk (v : Fin 19) (i : ℕ) : Fin 19 := Nat.rec v (fun _ prev=>succ prev) i
  have same (v : Fin 19) (i : ℕ) : m.testBit (walk v i).val=m.testBit v.val := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hs (walk v i)).2.trans ih
  refine ⟨fun i=>(walk 3 i).val,fun i=>(walk 8 i).val,rfl,rfl,?_,?_⟩
  · intro i
    exact ⟨(hs (walk 3 i)).1,(hs (walk 8 i)).1⟩
  · intro i j eq
    have e := (same 3 i).symm.trans ((congrArg m.testBit eq).trans (same 8 j))
    change m.testBit 3=m.testBit 8 at e
    simp [h3,h8] at e

end PEqualNP.Outside.L_lib_29371_aux

theorem PEqualNP.Outside.L_lib_29371 :
let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [15, 16], [5, 6], [6, 7], [7, 17], [8, 9], [9, 10], [0, 10], [0, 18], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5, 16], [4, 5], [7, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  change ∀ M : List (List ℕ), M.length = 19 →
    (∀ v : ℕ, v < 19 → (∀ w ∈ PEqualNP.Outside.L_lib_29371_aux.N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  intro M _ h
  obtain ⟨f,mem,next⟩ := PEqualNP.Outside.L_lib_29371_aux.choiceFit M h
  obtain ⟨m,win⟩ := PEqualNP.Outside.L_lib_29371_aux.certify f mem
  exact PEqualNP.Outside.L_lib_29371_aux.paths M f m h next win
