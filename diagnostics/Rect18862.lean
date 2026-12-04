import PEqualNP.Defs
namespace Rect18862
abbrev Shore := Fin 13 → Bool
abbrev W := Shore → Shore → Bool
def adj (i j : Fin 13) : Bool := decide ((i.val+j.val)%13 ∈ ([0,1,3,9]:List Nat))
def one (i : Fin 13) : Shore := fun j => decide (i=j)
def apartL (j : Fin 13) : Shore := fun i => !(adj i j)
def apartP (i : Fin 13) : Shore := fun j => !(adj i j)
def Off (w : W) : Prop := w (fun _=>true) (fun _=>false)=false ∧
  w (fun _=>false) (fun _=>true)=false ∧ (∀ j, w (apartL j) (one j)=false) ∧
  (∀ i, w (one i) (apartP i)=false)
def Rect (w : W) : Prop := ∃ a b : Shore → Bool, ∀ x y, w x y = (a x && b y)
def Pure (w : W) : Prop := (∃ a : Shore → Bool, ∀ x y, w x y=a x) ∨
  (∃ b : Shore → Bool, ∀ x y, w x y=b y)
def meet (a b : W) : W := fun x y => a x y && b x y
def join (a b : W) : W := fun x y => a x y || b x y
theorem pureRect {w : W} (h : Pure w) : Rect w := by
  rcases h with ⟨a,ha⟩|⟨b,hb⟩
  · exact ⟨a,fun _=>true,fun x y => by simp [ha]⟩
  · exact ⟨fun _=>true,b,fun x y => by simp [hb]⟩
theorem rectMeet {a b : W} (ha : Rect a) (hb : Rect b) : Rect (meet a b) := by
  obtain ⟨u,v,hu⟩ := ha
  obtain ⟨z,t,hz⟩ := hb
  refine ⟨fun x=>u x && z x,fun y=>v y && t y,?_⟩
  intro x y
  simp only [meet,hu,hz]
  cases u x <;> cases v y <;> cases z x <;> cases t y <;> decide
theorem offMeetLeft {a b : W} (s : Off a) : Off (meet a b) := by
  obtain ⟨h,i,j,k⟩ := s
  exact ⟨by simp [meet,h],by simp [meet,i],fun x=>by simp [meet,j],fun x=>by simp [meet,k]⟩
theorem offMeetRight {a b : W} (s : Off b) : Off (meet a b) := by
  have e : meet a b=meet b a := by funext x y; exact Bool.and_comm _ _
  rw [e]
  exact offMeetLeft s

inductive Build (S : Set W) : Set W → Prop
 | nil : Build S S
 | addAnd {B a b} : Build S B → a∈B → b∈B → Build S (insert (meet a b) B)
 | addOr {B a b} : Build S B → a∈B → b∈B → (Pure (join a b) ∨ Off (join a b)) →
     Build S (insert (join a b) B)

theorem bankRect {S B : Set W} (seed : ∀ w∈S, Pure w) (t : Build S B) :
  ∀ w∈B, Off w ∨ Rect w := by
  induction t with
  | nil => exact fun w h => Or.inr (pureRect (seed w h))
  | addAnd t ha hb ih =>
    intro w hw
    rcases hw with rfl|e
    · rcases ih _ ha with o|a
      · exact Or.inl (offMeetLeft o)
      rcases ih _ hb with o|b
      · exact Or.inl (offMeetRight o)
      exact Or.inr (rectMeet a b)
    · exact ih _ e
  | addOr t ha hb h ih =>
    intro w hw
    rcases hw with rfl|e
    · exact h.elim (fun p=>Or.inr (pureRect p)) Or.inl
    · exact ih _ e

def leS (x y : Shore) : Prop := ∀ i, x i=true → y i=true
def Mono (w : W) : Prop := ∀ x x' y y', leS x x' → leS y y' → w x y=true → w x' y'=true

theorem flagSafe {w : W} (hm : Mono w) (s : Off w) {i j : Fin 13}
    (h : w (one i) (one j)=true) : adj i j=true := by
  by_contra hn
  have he : leS (one i) (apartL j) := by
    intro k hk
    have eq : i=k := of_decide_eq_true hk
    subst k
    simp [apartL,Bool.eq_false_of_not_eq_true hn]
  have z := hm _ _ _ _ he (fun k a=>a) h
  rw [s.2.2.1 j] at z
  contradiction

theorem noSquare : ∀ a b c d : Fin 13, a≠b → c≠d → adj a c=true →
    adj a d=true → adj b c=true → adj b d=false := by decide +kernel

theorem star {w : W} (hm : Mono w) (s : Off w) (hr : Rect w)
    (i j : Fin 13) (h : w (one i) (one j)=true) :
    (∀ p l, w (one p) (one l)=true → p=i) ∨ (∀ p l, w (one p) (one l)=true → l=j) := by
  classical
  by_cases caseP : ∀ p l, w (one p) (one l)=true → p=i
  · exact Or.inl caseP
  right
  push_neg at caseP
  obtain ⟨b,d,bd,bi⟩ := caseP
  obtain ⟨u,v,f⟩ := hr
  have hi := Bool.and_eq_true_iff.mp ((f _ _).symm.trans h)
  have hb := Bool.and_eq_true_iff.mp ((f _ _).symm.trans bd)
  intro x y xy
  have hx := Bool.and_eq_true_iff.mp ((f _ _).symm.trans xy)
  by_contra yj
  have mix (p l : Fin 13) (hp : u (one p)=true) (hl : v (one l)=true) : adj p l=true :=
    flagSafe hm s (by rw [f,hp,hl]; decide)
  have neg := noSquare i b j y (Ne.symm bi) (Ne.symm yj)
    (mix i j hi.1 hi.2) (mix i y hi.1 hx.2) (mix b j hb.1 hi.2)
  rw [mix b y hb.1 hx.2] at neg
  contradiction
end Rect18862
