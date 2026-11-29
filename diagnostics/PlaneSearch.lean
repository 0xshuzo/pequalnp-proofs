import Mathlib

namespace PlaneSearch
open Finset
variable {D F : Type*} [AddCommGroup D] [DecidableEq D]

def plane (a b : D) : Finset D := {0, a, b, a+b}

def hits (S : F → D → Prop) (a b : D) :=
  ∀ f, ∃ z ∈ plane a b, S f z

def basic (S : F → D → Prop) (a : D) :=
  ∀ f, S f 0 ∨ S f a

private theorem swap (a b : D) : plane a b = plane b a := by
  ext z
  simp only [plane, mem_insert, mem_singleton]
  rw [add_comm a b]
  tauto

private theorem shear (twice : ∀ x : D, x+x=0) (a b : D) :
    plane a (a+b) = plane a b := by
  have h : a+(a+b) = b := by rw [← add_assoc, twice, zero_add]
  ext z
  simp only [plane, mem_insert, mem_singleton, h]
  tauto

theorem search (S : F → D → Prop) (twice : ∀ x : D, x+x=0)
    (first : F) (hf : ¬S first 0) (next : D → F)
    (hn : ∀ a, ¬basic S a → ¬S (next a) 0 ∧ ¬S (next a) a) :
    (∃ a b, hits S a b) ↔
     ∃ a, S first a ∧ (basic S a ∨ ∃ b, S (next a) b ∧ hits S a b) := by
  classical
  constructor
  · rintro ⟨a,b,good⟩
    obtain ⟨x,hx,hs⟩ := good first
    have which : x=0 ∨ x=a ∨ x=b ∨ x=a+b := by simpa [plane] using hx
    have move : ∃ c, plane x c = plane a b := by
      rcases which with hz|ha|hb|hc
      · exact (hf (hz ▸ hs)).elim
      · exact ⟨b,by rw [ha]⟩
      · subst x
        exact ⟨a,swap b a⟩
      · subst x
        exact ⟨a,(swap (a+b) a).trans (shear twice a b)⟩
    obtain ⟨c,hc⟩ := move
    have good' : hits S x c := by simpa only [hits,hc] using good
    refine ⟨x,hs,?_⟩
    by_cases done' : basic S x
    · exact Or.inl done'
    right
    obtain ⟨y,hy,hys⟩ := good' (next x)
    have ys : y=0 ∨ y=x ∨ y=c ∨ y=x+c := by simpa [plane] using hy
    rcases ys with h|h|h|h
    · exact ((hn x done').1 (h ▸ hys)).elim
    · exact ((hn x done').2 (h ▸ hys)).elim
    · exact ⟨c,h ▸ hys,good'⟩
    · refine ⟨x+c,h ▸ hys,?_⟩
      simpa only [hits,shear twice x c] using good'
  · rintro ⟨a,_,h|⟨b,_,good⟩⟩
    · refine ⟨a,0,?_⟩
      intro f
      rcases h f with v|v
      · exact ⟨0,by simp [plane],v⟩
      · exact ⟨a,by simp [plane],v⟩
    · exact ⟨a,b,good⟩

end PlaneSearch
