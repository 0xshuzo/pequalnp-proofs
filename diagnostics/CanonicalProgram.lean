import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18541.Complete.Marker
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm PEqualNP.BlindGate
abbrev Signal (n : ℕ) := (Fin n→Bool)→Bool
def sig {n : ℕ} (C : Circuit) (w : ℕ) : Signal n := fun x=>wireValue C n x w
inductive Build {n : ℕ} (base : Set (Signal n)) : ℕ → Set (Signal n) → Prop
| start : Build base 0 base
| either {k R} (h : Build base k R) (a b : Signal n) (ha : a∈R) (hb : b∈R) :
    Build base (k+1) (insert (fun x=>a x || b x) R)
| both {k R} (h : Build base k R) (a b : Signal n) (ha : a∈R) (hb : b∈R) :
    Build base (k+1) (insert (fun x=>a x && b x) R)
end PEqualNP.Outside.L_meta_18541.Complete.Marker
namespace PEqualNP.Outside.L_meta_18541.Complete.Marker

def Toward {n : ℕ} (goal f g : Signal n) :=
  ∀ x,(goal x=true → f x=true → g x=true) ∧ (goal x=false → g x=true → f x=true)
theorem towardSelf {n : ℕ} (goal f : Signal n) : Toward goal f f :=
  fun _=>⟨fun _ h=>h,fun _ h=>h⟩
theorem towardOr {n : ℕ} {goal a b c d : Signal n} (ac : Toward goal a c) (bd : Toward goal b d) :
    Toward goal (fun x=>a x || b x) (fun x=>c x || d x) := by
  intro x
  have ha:=ac x;have hb:=bd x
  simp only [Bool.or_eq_true]
  tauto
theorem towardAnd {n : ℕ} {goal a b c d : Signal n} (ac : Toward goal a c) (bd : Toward goal b d) :
    Toward goal (fun x=>a x && b x) (fun x=>c x && d x) := by
  intro x
  have ha:=ac x;have hb:=bd x
  simp only [Bool.and_eq_true]
  tauto
def CoversToward {n : ℕ} (goal : Signal n) (R S : Set (Signal n)) :=
  ∀ f∈R,∃ g∈S,Toward goal f g
theorem coversAdd {n : ℕ} {goal a b : Signal n} {R S : Set (Signal n)}
    (cover : CoversToward goal R S) (ab : Toward goal a b) :
    CoversToward goal (insert a R) (insert b S) := by
  intro f hf
  rcases Set.mem_insert_iff.mp hf with rfl|prior
  · exact ⟨_,Set.mem_insert _ _,ab⟩
  · obtain ⟨g,hg,fg⟩ := cover f prior
    exact ⟨g,Set.mem_insert_of_mem _ hg,fg⟩
theorem changeBase {n : ℕ} {goal : Signal n} {B D R : Set (Signal n)} {k : ℕ}
    (b : Build B k R) (d : CoversToward goal B D) :
    ∃ S,Build D k S ∧ CoversToward goal R S := by
  induction b with
  | start => exact ⟨D,Build.start,d⟩
  | either h a b ha hb ih =>
    obtain ⟨S,hs,c⟩ := ih
    obtain ⟨a',ha',ca⟩ := c a ha
    obtain ⟨b',hb',cb⟩ := c b hb
    exact ⟨_,Build.either hs _ _ ha' hb',coversAdd c (towardOr ca cb)⟩
  | both h a b ha hb ih =>
    obtain ⟨S,hs,c⟩ := ih
    obtain ⟨a',ha',ca⟩ := c a ha
    obtain ⟨b',hb',cb⟩ := c b hb
    exact ⟨_,Build.both hs _ _ ha' hb',coversAdd c (towardAnd ca cb)⟩

def optimum {n : ℕ} (goal lo hi : Signal n) : Signal n :=
  fun x=>lo x || (goal x && hi x)
theorem chooseBest {n : ℕ} {goal lo hi f : Signal n} (bounds : ∀ x,
    (lo x=true → f x=true) ∧ (f x=true → hi x=true)) : Toward goal f (optimum goal lo hi) := by
  intro x;constructor
  · intro yes fx
    simp [optimum,yes,(bounds x).2 fx]
  · intro no hy
    apply (bounds x).1
    simpa [optimum,no] using hy
theorem finalGoal {n : ℕ} {goal g : Signal n} (rel : Toward goal goal g) : g=goal := by
  funext x
  obtain ⟨yes,no⟩:=rel x
  cases h:goal x <;> cases k:g x <;> simp_all
theorem transportGoal {n : ℕ} {goal : Signal n} {B D R : Set (Signal n)} {k : ℕ}
    (b : Build B k R) (g : goal∈R) (d : CoversToward goal B D) :
    ∃ S,Build D k S ∧ goal∈S := by
  obtain ⟨S,hs,c⟩:=changeBase b d
  obtain ⟨f,hf,fg⟩:=c goal g
  exact ⟨S,hs,finalGoal fg ▸ hf⟩
end PEqualNP.Outside.L_meta_18541.Complete.Marker
