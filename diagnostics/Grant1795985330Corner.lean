import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_25454.Corner
inductive Form where
  | var : ℕ → Form
  | not : Form → Form
  | and : Form → Form → Form
  | or  : Form → Form → Form

def Form.eval (x : ℕ → Bool) : Form → Bool
  | .var w   => x w
  | .not f   => !(f.eval x)
  | .and l r => l.eval x && r.eval x
  | .or  l r => l.eval x || r.eval x

def Form.vars : Form → Finset ℕ
  | .var w   => {w}
  | .not f   => f.vars
  | .and l r => l.vars ∪ r.vars
  | .or  l r => l.vars ∪ r.vars

def Form.nots : Form → ℕ
  | .var _   => 0
  | .not f   => f.nots + 1
  | .and l r => l.nots + r.nots
  | .or  l r => l.nots + r.nots

def Form.bins : Form → ℕ
  | .var _   => 0
  | .not f   => f.bins
  | .and l r => l.bins + r.bins + 1
  | .or  l r => l.bins + r.bins + 1

def Form.ReadOnce : Form → Prop
  | .var _   => True
  | .not f   => f.ReadOnce
  | .and l r => l.ReadOnce ∧ r.ReadOnce ∧ Disjoint l.vars r.vars
  | .or  l r => l.ReadOnce ∧ r.ReadOnce ∧ Disjoint l.vars r.vars


abbrev V := Fin 4
abbrev B := BitVec 8
def raw : V → B := ![49,194,84,168]
abbrev State := Finset V × B
def bank : List State := [(∅,0),({0},0),({0},49),({1},0),({1},194),({0,1},0),({0,1},49),({0,1},194),({0,1},243),({2},0),({2},84),({0,2},0),({0,2},16),({0,2},49),({0,2},84),({0,2},117),({1,2},0),({1,2},64),({1,2},84),({1,2},194),({1,2},214),({0,1,2},0),({0,1,2},16),({0,1,2},49),({0,1,2},64),({0,1,2},80),({0,1,2},84),({0,1,2},113),({0,1,2},117),({0,1,2},194),({0,1,2},210),({0,1,2},214),({0,1,2},243),({0,1,2},247),({3},0),({3},168),({0,3},0),({0,3},32),({0,3},49),({0,3},168),({0,3},185),({1,3},0),({1,3},128),({1,3},168),({1,3},194),({1,3},234),({0,1,3},0),({0,1,3},32),({0,1,3},49),({0,1,3},128),({0,1,3},160),({0,1,3},168),({0,1,3},177),({0,1,3},185),({0,1,3},194),({0,1,3},226),({0,1,3},234),({0,1,3},243),({0,1,3},251),({2,3},0),({2,3},84),({2,3},168),({2,3},252),({0,2,3},0),({0,2,3},16),({0,2,3},32),({0,2,3},48),({0,2,3},49),({0,2,3},84),({0,2,3},116),({0,2,3},117),({0,2,3},168),({0,2,3},184),({0,2,3},185),({0,2,3},252),({0,2,3},253),({1,2,3},0),({1,2,3},64),({1,2,3},84),({1,2,3},128),({1,2,3},168),({1,2,3},192),({1,2,3},194),({1,2,3},212),({1,2,3},214),({1,2,3},232),({1,2,3},234),({1,2,3},252),({1,2,3},254),({0,1,2,3},0),({0,1,2,3},16),({0,1,2,3},32),({0,1,2,3},48),({0,1,2,3},49),({0,1,2,3},64),({0,1,2,3},80),({0,1,2,3},84),({0,1,2,3},96),({0,1,2,3},113),({0,1,2,3},116),({0,1,2,3},117),({0,1,2,3},128),({0,1,2,3},144),({0,1,2,3},160),({0,1,2,3},168),({0,1,2,3},177),({0,1,2,3},184),({0,1,2,3},185),({0,1,2,3},192),({0,1,2,3},194),({0,1,2,3},210),({0,1,2,3},212),({0,1,2,3},214),({0,1,2,3},226),({0,1,2,3},232),({0,1,2,3},234),({0,1,2,3},240),({0,1,2,3},241),({0,1,2,3},242),({0,1,2,3},243),({0,1,2,3},244),({0,1,2,3},245),({0,1,2,3},246),({0,1,2,3},247),({0,1,2,3},248),({0,1,2,3},249),({0,1,2,3},250),({0,1,2,3},251),({0,1,2,3},252),({0,1,2,3},253),({0,1,2,3},254),({0,1,2,3},255)]

set_option maxRecDepth 3000 in
theorem start : ((∅,0):State)∈bank ∧ ∀i:V,(({i},raw i):State)∈bank := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem combine : ∀ a∈bank,∀ b∈bank,Disjoint a.1 b.1 →
    (a.1∪b.1,a.2 &&& b.2)∈bank ∧ (a.1∪b.1,a.2 ||| b.2)∈bank := by decide +kernel
theorem reject : ∀ a∈bank,a.2 ≠ 112 := by decide +kernel
def support (z : V→Nat) (f : Form) := Finset.univ.filter (fun i => z i ∈ f.vars)
noncomputable def input (z : V→Nat) (w : Nat) : B :=
  if h : ∃ i, z i=w then raw (Classical.choose h) else 0
noncomputable def word (z : V→Nat) : Form → B
  | .var w => input z w
  | .not _ => 0
  | .and f g => word z f &&& word z g
  | .or f g => word z f ||| word z g
theorem parts (z : V→Nat) (f g : Form) (hd : Disjoint f.vars g.vars) :
    Disjoint (support z f) (support z g) := by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  exact (Finset.disjoint_left.mp hd) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
theorem merge (z : V→Nat) (f g : Form) :
    support z (.and f g) = support z f ∪ support z g := by ext i;simp [support,Form.vars]
theorem reads (z : V→Nat) (hz : Function.Injective z) (f : Form) (ro : f.ReadOnce) (hn : f.nots=0) :
    (support z f,word z f)∈bank := by
  classical
  induction f with
  | var w =>
    by_cases h : ∃i,z i=w
    · let j := Classical.choose h
      have key : z j=w := Classical.choose_spec h
      have hs : support z (.var w)={j} := by
        ext i
        simp only [support,Form.vars,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        rw [←key]
        exact hz.eq_iff
      rw [hs]; exact (show (({j},input z w):State)∈bank from by simp only [input,dif_pos h];exact start.2 j)
    · have hs : support z (.var w)=∅ := by
        ext i
        simp only [support,Form.vars,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Finset.notMem_empty,iff_false]
        exact fun e=>h ⟨_,e⟩
      rw [hs]; change ((∅,input z w):State)∈bank; rw [input,dif_neg h]; exact start.1
  | not f ih => simp [Form.nots] at hn
  | and f g ih jh =>
    obtain ⟨hf,hg,hd⟩ := ro
    change f.nots+g.nots=0 at hn
    rw [merge]; exact (combine _ (ih hf (by omega)) _ (jh hg (by omega)) (parts z f g hd)).1
  | or f g ih jh =>
    obtain ⟨hf,hg,hd⟩ := ro
    change f.nots+g.nots=0 at hn
    change (support z (.and f g), word z f ||| word z g)∈bank
    rw [merge]
    exact (combine _ (ih hf (by omega)) _ (jh hg (by omega)) (parts z f g hd)).2
theorem noCorner (z : V→Nat) (hz : Function.Injective z) (f : Form) (ro : f.ReadOnce) (hn : f.nots=0) :
    word z f ≠112 := reject _ (reads z hz f ro hn)
theorem word_get (z : V→Nat) (f : Form) (hn : f.nots=0) (t : Nat) :
    (word z f).getLsbD t = f.eval (fun w=>(input z w).getLsbD t) := by
  induction f with
  | var w => rfl
  | not f ih => simp [Form.nots] at hn
  | and f g ih jh =>
    change f.nots+g.nots=0 at hn
    simp [word,Form.eval,ih (by omega),jh (by omega)]
  | or f g ih jh =>
    change f.nots+g.nots=0 at hn
    simp [word,Form.eval,ih (by omega),jh (by omega)]
end PEqualNP.Outside.L_meta_25454.Corner
