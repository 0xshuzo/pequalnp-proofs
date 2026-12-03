import PEqualNP.Defs

namespace PEqualNP.Outside.Deletions32577
open Finset
variable {E : Type} [DecidableEq E]

def within (B : Finset (Finset E)) (A : Finset E) :=
  B.filter (fun s => s ⊆ A)

theorem erase_eq (B : Finset (Finset E)) (A : Finset E) (e : E) :
    within B (A.erase e) = (within B A).filter (fun s => e ∉ s) := by
  ext s
  simp only [within, mem_filter]
  constructor
  · rintro ⟨hb,hs⟩
    exact ⟨⟨hb,hs.trans (erase_subset _ _)⟩, fun he => (mem_erase.mp (hs he)).1 rfl⟩
  · rintro ⟨⟨hb,hs⟩,hne⟩
    exact ⟨hb,fun x hx => mem_erase.mpr ⟨by rintro rfl; exact hne hx,hs hx⟩⟩

theorem half (B : Finset (Finset E))
    (down : ∀ s ∈ B, ∀ t ⊆ s, t ∈ B) (A : Finset E) (e : E) :
    (within B A).card ≤ 2*(within B (A.erase e)).card := by
  classical
  let S := within B A
  have inj : (S.filter (fun x => e ∈ x)).card ≤ (S.filter (fun x => e ∉ x)).card := by
    apply card_le_card_of_injOn (fun x => x.erase e)
    · intro x hx
      obtain ⟨hS,hin⟩ := mem_filter.mp hx
      obtain ⟨hB,hA⟩ := mem_filter.mp hS
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨down _ hB _ (erase_subset _ _),
        (erase_subset _ _).trans hA⟩,notMem_erase _ _⟩
    · intro x hx y hy eq
      have ex := (mem_filter.mp hx).2
      have ey := (mem_filter.mp hy).2
      simpa only [insert_erase ex,insert_erase ey] using congrArg (insert e) eq
  have split := card_filter_add_card_filter_not (s:=S) (fun x => e ∈ x)
  rw [erase_eq]
  change S.card ≤ 2*(S.filter (fun x => e ∉ x)).card
  omega

def counts (B : Finset (Finset E)) (A : Finset E) (xs : List E) : List Nat :=
  match xs with
  | [] => [(within B A).card]
  | e::rest => (within B A).card :: counts B (A.erase e) rest

noncomputable def ratioProd : List Nat → ℝ
  | a::b::rs => ((b:ℝ)/a)*ratioProd (b::rs)
  | _ => 1

def terminal (A : Finset E) (xs : List E) := xs.foldl (fun S e => S.erase e) A

theorem pos {B : Finset (Finset E)} (zero : ∅ ∈ B) (A : Finset E) : 0 < (within B A).card :=
  Finset.card_pos.mpr ⟨∅,mem_filter.mpr ⟨zero,empty_subset _⟩⟩

theorem telescope (B : Finset (Finset E)) (zero : ∅ ∈ B) (xs : List E) (A : Finset E) :
    ((within B A).card:ℝ)*ratioProd (counts B A xs) = (within B (terminal A xs)).card := by
  induction xs generalizing A with
  | nil => simp [counts,ratioProd,terminal]
  | cons e xs ih =>
    have nz : ((within B A).card:ℝ)≠0 := by exact_mod_cast (pos zero A).ne'
    have form : ratioProd (counts B A (e::xs)) =
        ((within B (A.erase e)).card:ℝ)/(within B A).card * ratioProd (counts B (A.erase e) xs) := by
      cases xs <;> rfl
    rw [form]
    calc
      _ = ((within B (A.erase e)).card:ℝ) * ratioProd (counts B (A.erase e) xs) := by field_simp
      _ = _ := ih (A.erase e)

theorem terminal_eq (A : Finset E) (xs : List E) :
    terminal A xs = A \ xs.toFinset := by
  induction xs generalizing A with
  | nil => simp [terminal]
  | cons e xs ih =>
    change terminal (A.erase e) xs = _
    rw [ih]
    ext x
    simp only [mem_sdiff, mem_erase, List.toFinset_cons, mem_insert]
    tauto

theorem all (B : Finset (Finset E)) (zero : ∅ ∈ B) (xs : List E) :
    ((within B xs.toFinset).card:ℝ) * ratioProd (counts B xs.toFinset xs) = 1 := by
  rw [telescope B zero,terminal_eq,Finset.sdiff_self]
  have single : within B ∅ = {∅} := by
    ext s
    by_cases h : s=∅
    · subst s; simp [within,zero]
    · simp [within,h]
  simp [single]

end PEqualNP.Outside.Deletions32577
