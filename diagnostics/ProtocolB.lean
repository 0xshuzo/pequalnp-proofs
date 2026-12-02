import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_20583.Protocol
/-- The output is read by the second party. True marks a message from the first party. -/
inductive Protocol (X Y : Type) : List Bool → Type
  | answer (f : Y → Bool) : Protocol X Y []
  | send {s} (f : X → Bool) (next : Bool → Protocol X Y s) : Protocol X Y (true::s)
  | ask {s} (f : Y → Bool) (next : Bool → Protocol X Y s) : Protocol X Y (false::s)
def run {X Y : Type} : {s : List Bool} → Protocol X Y s → X → Y → Bool
  | _,.answer f,_,y => f y
  | _,.send f n,x,y => run (n (f x)) x y
  | _,.ask f n,x,y => run (n (f y)) x y
def Behavior : List Bool → Type
  | [] => Unit
  | true::s => Bool × Behavior s
  | false::s => Bool → Behavior s
def finite : (s : List Bool) → Fintype (Behavior s)
  | [] => inferInstanceAs (Fintype Unit)
  | true::s => letI := finite s; inferInstanceAs (Fintype (Bool × Behavior s))
  | false::s => letI := finite s; inferInstanceAs (Fintype (Bool → Behavior s))
attribute [local instance] finite
def code {X Y : Type} : {s : List Bool} → Protocol X Y s → X → Behavior s
  | _,.answer _,_ => ()
  | _,.send f n,x => (f x,code (n (f x)) x)
  | _,.ask _ n,x => fun b => code (n b) x
def read {X Y : Type} : {s : List Bool} → Protocol X Y s → Behavior s → Y → Bool
  | _,.answer f,_,y => f y
  | _,.send _ n,v,y => read (n v.1) v.2 y
  | _,.ask f n,v,y => read (n (f y)) (v (f y)) y
theorem read_code {X Y : Type} {s : List Bool} (p : Protocol X Y s) (x : X) (y : Y) :
    read p (code p x) y = run p x y := by
  induction p with
  | answer => rfl
  | send f n ih => exact ih (f x)
  | ask f n ih => exact ih (f y)
def count : List Bool → ℕ
  | [] => 1
  | true::s => 2 * count s
  | false::s => count s ^ 2
theorem card (s : List Bool) : Fintype.card (Behavior s) = count s := by
  induction s with
  | nil => exact Fintype.card_unit
  | cons b s ih =>
    cases b
    · change Fintype.card (Bool → Behavior s) = count s ^ 2
      rw [Fintype.card_fun,Fintype.card_bool,ih]
    · change Fintype.card (Bool × Behavior s) = 2 * count s
      rw [Fintype.card_prod,Fintype.card_bool,ih]
theorem short (s : List Bool) (h : s.length ≤ 3) : count s ≤ 16 := by
  rcases s with _ | ⟨a,s⟩
  · decide
  rcases s with _ | ⟨b,s⟩
  · cases a <;> decide
  rcases s with _ | ⟨c,s⟩
  · cases a <;> cases b <;> decide
  rcases s with _ | ⟨d,s⟩
  · cases a <;> cases b <;> cases c <;> decide
  · simp only [List.length_cons] at h
    omega
theorem shortTwo (s : List Bool) (h : s.length ≤ 2) : count s ≤ 4 := by
  rcases s with _ | ⟨a,s⟩
  · decide
  rcases s with _ | ⟨b,s⟩
  · cases a <;> decide
  rcases s with _ | ⟨c,s⟩
  · cases a <;> cases b <;> decide
  · simp only [List.length_cons] at h
    omega
theorem fewProfiles {X Y : Type} {s : List Bool} (p : Protocol X Y s)
    (xs : Finset X) (hs : s.length ≤ 3) :
    (by classical exact (xs.image (run p)).card) ≤ 16 := by
  classical
  have sub : xs.image (run p) ⊆ (Finset.univ : Finset (Behavior s)).image (read p) := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨code p x,Finset.mem_univ _,funext (read_code p x)⟩
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ (Finset.univ : Finset (Behavior s)).card := Finset.card_image_le
    _ ≤ 16 := by rw [Finset.card_univ,card];exact short s hs
theorem fewProfilesTwo {X Y : Type} {s : List Bool} (p : Protocol X Y s)
    (xs : Finset X) (hs : s.length ≤ 2) :
    (by classical exact (xs.image (run p)).card) ≤ 4 := by
  classical
  have sub : xs.image (run p) ⊆ (Finset.univ : Finset (Behavior s)).image (read p) := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨code p x,Finset.mem_univ _,funext (read_code p x)⟩
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ (Finset.univ : Finset (Behavior s)).card := Finset.card_image_le
    _ ≤ 4 := by rw [Finset.card_univ,card];exact shortTwo s hs
end PEqualNP.Outside.L_meta_20583.Protocol
