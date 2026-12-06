import PEqualNP.Defs

-- The certificate interpreter and walk-realization proof are adapted from the third worker’s L_lib_29371 revision.
-- The literal graph and certificate below were computed for L_lib_29712.

namespace PEqualNP.Outside.L_lib_29712_aux

def N : List (List ℕ) := [[1, 3], [2, 7], [0, 11], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 2], [0, 12], [0, 1]]
abbrev Dom := ℕ → List ℕ

def needs (v : ℕ) : Bool := (N.getD v []).length < 3
def initial (v : ℕ) : List ℕ :=
  if needs v then (List.range 13).filter (fun w=>decide (w ≠ v ∧ w ∉ N.getD v [])) else [0]
def home (m v w : ℕ) : Bool := m.testBit v == m.testBit w
def good (m v w : ℕ) : Bool := (N.getD v []).any (home m v) || (needs v && home m v w)
def secure (d : Dom) (m ex : ℕ) : Bool :=
  m.testBit 5 && !(m.testBit 11) &&
    (List.range 13).all (fun v=>v == ex || (d v).all (good m v))

def fits (f : ℕ→ℕ) (d : Dom) := ∀v<13,f v∈d v
def solves (f : ℕ→ℕ) (m : ℕ) := m.testBit 5=true ∧ m.testBit 11=false ∧
  ∀v<13,good m v (f v)=true

def upd (d : Dom) (v : ℕ) (a : List ℕ) : Dom := fun j=>if j=v then a else d j
theorem updateFit {f : ℕ→ℕ} {d : Dom} (h : fits f d) (v : ℕ) (a : List ℕ)
    (one : v<13 → f v∈a) : fits f (upd d v a) := by
  intro j hj
  by_cases eq : j=v
  · subst j;simpa [upd] using one hj
  · simpa [upd,eq] using h j hj

theorem claim {f : ℕ→ℕ} {m ex : ℕ} {d : Dom} (h : fits f d) (s : secure d m ex=true)
    (one : ex<13 → good m ex (f ex)=true) : solves f m := by
  have hs : (m.testBit 5=true ∧ m.testBit 11=false) ∧
      (List.range 13).all (fun v=>v == ex || (d v).all (good m v))=true := by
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
    if a.1=0 then secure d v 13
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
    change (if a.1=0 then secure d v 13 else if a.1=1 then
      secure d m v && visit p k (i+1) (upd d v ((d v).filter (fun w=> !(good m v w))))
      else if a.1=2 then visit p k (i+1) (upd d v [m]) &&
        visit p k a.2.2.2 (upd d v ((d v).filter (fun w=>w != m))) else false)=true at ok
    by_cases z : a.1=0
    · have s : secure d v 13=true := by simpa only [z,if_true] using ok
      exact ⟨v,claim h s (by omega)⟩
    by_cases t : a.1=1
    · have both : secure d m v=true ∧ visit p k (i+1) (upd d v ((d v).filter (fun w=> !(good m v w))))=true := by
        rw [if_neg z,if_pos t] at ok
        exact Bool.and_eq_true_iff.mp ok
      by_cases one : v<13 → good m v (f v)=true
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
  (1,6,2041,0),
  (1,10,6114,0),
  (1,5,1977,0),
  (1,12,419,0),
  (1,9,5090,0),
  (1,11,4515,0),
  (1,2,1660,0),
  (1,8,4578,0),
  (1,7,4322,0),
  (1,4,5094,0),
  (1,10,125,0),
  (1,6,6136,0),
  (1,0,1978,0),
  (1,3,5046,0),
  (1,5,6072,0),
  (1,1,4194,0),
  (1,1,2037,0),
  (1,12,1915,0),
  (1,9,1149,0),
  (1,11,6011,0),
  (1,8,1661,0),
  (1,7,1917,0),
  (1,0,5118,0),
  (1,4,6054,0),
  (1,0,101,0),
  (2,5,2,55),
  (2,10,3,41),
  (1,0,6122,0),
  (1,2,4222,0),
  (1,1,1020,0),
  (1,1,4218,0),
  (1,2,252,0),
  (1,7,884,0),
  (1,0,6010,0),
  (1,7,4346,0),
  (1,8,380,0),
  (1,4,1380,0),
  (1,9,1396,0),
  (1,3,882,0),
  (1,0,5882,0),
  (0,549,0,0),
  (1,3,2034,0),
  (1,3,109,0),
  (1,2,4214,0),
  (1,1,1020,0),
  (1,1,4210,0),
  (1,2,252,0),
  (1,7,884,0),
  (1,3,6002,0),
  (1,7,4338,0),
  (1,8,380,0),
  (1,4,1380,0),
  (1,9,1396,0),
  (1,3,5874,0),
  (0,557,0,0),
  (2,10,3,70),
  (1,0,6122,0),
  (1,2,4222,0),
  (1,1,1020,0),
  (1,1,4218,0),
  (1,2,252,0),
  (1,7,884,0),
  (1,0,6010,0),
  (1,7,4346,0),
  (1,8,380,0),
  (1,4,1380,0),
  (1,9,1396,0),
  (1,3,882,0),
  (1,0,5882,0),
  (0,613,0,0),
  (1,3,2034,0),
  (1,3,109,0),
  (1,2,4214,0),
  (1,1,1020,0),
  (1,1,4210,0),
  (1,2,252,0),
  (1,7,884,0),
  (1,3,6002,0),
  (1,7,4338,0),
  (1,8,380,0),
  (1,4,1380,0),
  (1,9,1396,0),
  (1,3,5874,0),
  (0,621,0,0)
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem pass : visit witness 84 0 initial=true := by decide

theorem certify (f : ℕ→ℕ) (h : fits f initial) : ∃m,solves f m := visitSound witness 84 0 f initial h pass
theorem choiceFit (M : List (List ℕ))
    (h : ∀ v : ℕ, v<13 →
      (∀w∈N.getD v [],w∈M.getD v []) ∧
      (∀w∈M.getD v [],w<13 ∧ w≠v) ∧ 3≤(M.getD v []).toFinset.card) :
    ∃f : ℕ→ℕ,fits f initial ∧ ∀v<13,needs v=true → f v∈M.getD v [] := by
  classical
  have chooseOne : ∀v : ℕ, ∃w : ℕ, (v<13 → w∈initial v) ∧
      (v<13 → needs v=true → w∈M.getD v []) := by
    intro v
    by_cases hv : v<13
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
    (h : ∀ v : ℕ, v<13 →
      (∀w∈N.getD v [],w∈M.getD v []) ∧
      (∀w∈M.getD v [],w<13 ∧ w≠v) ∧ 3≤(M.getD v []).toFinset.card)
    (hm : ∀v<13,needs v=true → f v∈M.getD v []) (sol : solves f m) :
    ∃p q : ℕ→ℕ,p 0=5 ∧ q 0=11 ∧
      (∀i : ℕ, p (i+1)∈M.getD (p i) [] ∧ q (i+1)∈M.getD (q i) []) ∧
      (∀i j : ℕ,p i≠q j) := by
  classical
  obtain ⟨h3,h8,win⟩:=sol
  have step : ∀v : Fin 13,∃w : Fin 13,w.val∈M.getD v.val [] ∧ m.testBit w.val=m.testBit v.val := by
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
  let walk (v : Fin 13) (i : ℕ) : Fin 13 := Nat.rec v (fun _ prev=>succ prev) i
  have same (v : Fin 13) (i : ℕ) : m.testBit (walk v i).val=m.testBit v.val := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hs (walk v i)).2.trans ih
  refine ⟨fun i=>(walk 5 i).val,fun i=>(walk 11 i).val,rfl,rfl,?_,?_⟩
  · intro i
    exact ⟨(hs (walk 5 i)).1,(hs (walk 11 i)).1⟩
  · intro i j eq
    have e := (same 5 i).symm.trans ((congrArg m.testBit eq).trans (same 11 j))
    change m.testBit 5=m.testBit 11 at e
    simp [h3,h8] at e

end PEqualNP.Outside.L_lib_29712_aux

theorem PEqualNP.Outside.L_lib_29712 :
let N : List (List ℕ) := [[1, 3], [2, 7], [0, 11], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 2], [0, 12], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  change ∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ PEqualNP.Outside.L_lib_29712_aux.N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)
  intro M _ h
  obtain ⟨f,mem,next⟩ := PEqualNP.Outside.L_lib_29712_aux.choiceFit M h
  obtain ⟨m,win⟩ := PEqualNP.Outside.L_lib_29712_aux.certify f mem
  exact PEqualNP.Outside.L_lib_29712_aux.paths M f m h next win
