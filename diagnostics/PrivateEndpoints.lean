import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9838.PrivateEndpoints
open Finset
variable {R C I J : Type} [DecidableEq R] [DecidableEq C] [Fintype C]

def hit (e : R → Finset C) (rows : Finset R) (cols : Finset C) : Prop :=
  ∃ r ∈ rows, ∃ c ∈ cols, c ∈ e r

def bit (s x : Finset C) : Prop := ∃ c ∈ s, c ∈ x

/-- Nonsingleton OR taps in any exterior row are insensitive on the private
    column test, including those drawn from the same partially deleted row. -/
theorem sameTap (e d : R → Finset C) (r s : R) (c : C) (raw : Finset C)
    (edge : c ∈ e r) (removed : c ∉ d r)
    (sub : ∀ i, d i ⊆ e i) (allowed : raw ⊆ d s) (large : 2 ≤ raw.card)
    (linear : ∀ i j : R, i ≠ j → ((e i) ∩ (e j)).card ≤ 1) :
    bit raw (univ \ e r) ↔ bit raw (insert c (univ \ e r)) := by
  constructor
  · rintro ⟨z,hz,hx⟩
    exact ⟨z,hz,mem_insert_of_mem hx⟩
  · rintro ⟨z,hz,hx⟩
    rcases mem_insert.mp hx with eq|hx
    · subst z
      by_contra no
      have incl : raw ⊆ (e r) ∩ (e s) := by
        intro y hy
        refine mem_inter.mpr ⟨?_,sub s (allowed hy)⟩
        by_contra out
        exact no ⟨y,hy,mem_sdiff.mpr ⟨mem_univ _,out⟩⟩
      have diff : r ≠ s := by
        rintro rfl
        exact removed (allowed hz)
      have cnt := (card_le_card incl).trans (linear r s diff)
      omega
    · exact ⟨z,hz,hx⟩

/-- Test any deleted edge against the ordinary exterior. Every decoder
must read both its raw endpoints even when all residual OR subexpressions
and arbitrarily many signals dominated by the exterior output are free. -/
theorem mandatory (e d : R → Finset C) (r : R) (c : C)
    (edge : c ∈ e r) (removed : c ∉ d r)
    (sub : ∀ i, d i ⊆ e i)
    (linear : ∀ i j : R, i ≠ j → ((e i) ∩ (e j)).card ≤ 1)
    (rs : Finset R) (cs : Finset C)
    (tap : I → Finset C) (paid : ∀ i, ∃ s, tap i ⊆ d s ∧ 2 ≤ (tap i).card)
    (extra : J → Finset R → Finset C → Prop)
    (masked : ∀ j a b, extra j a b → hit d a b)
    (decode : Finset R → Finset C → (I → Prop) → (J → Prop) → Prop)
    (ok : ∀ a b, hit e a b ↔ hit d a b ∨
      decode (a ∩ rs) (b ∩ cs) (fun i => bit (tap i) b) (fun j => extra j a b)) :
    r ∈ rs ∧ c ∈ cs := by
  classical
  have silent (a b) (off : ¬hit d a b) : (fun j => extra j a b) = (fun _ : J => False) := by
    funext j
    apply propext
    exact ⟨fun h => off (masked j _ _ h),False.elim⟩
  have noD (x : Finset C) (no : ∀ y ∈ x, y ∉ d r) : ¬ hit d {r} x := by
    rintro ⟨i,hi,y,hy,m⟩
    simp only [mem_singleton] at hi
    exact no y hy (hi ▸ m)
  constructor
  · by_contra nr
    have off := noD {c} (by simpa using removed)
    have absent : ¬hit d ∅ {c} := by simp [hit]
    have actual : hit e {r} {c} := ⟨r,by simp,c,by simp,edge⟩
    have dec := ((ok _ _).mp actual).resolve_left off
    have collapse : ({r} : Finset R) ∩ rs = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨eq,mem⟩ := mem_inter.mp hx
      exact nr ((mem_singleton.mp eq) ▸ mem)
    rw [silent _ _ off,collapse] at dec
    have impossible : hit e ∅ {c} := (ok _ _).mpr (Or.inr (by simpa [silent _ _ absent] using dec))
    simpa [hit] using impossible
  · by_contra nc
    let low : Finset C := univ \ e r
    let high : Finset C := insert c low
    have lowOff : ∀ y ∈ low, y ∉ e r := fun _ h => (mem_sdiff.mp h).2
    have off := noD low (fun y h hy => lowOff y h (sub r hy))
    have highOff := noD high (by
      intro y h
      rcases mem_insert.mp h with eq|h
      · exact eq.symm ▸ removed
      · exact fun hy => lowOff y h (sub r hy))
    have actual : hit e {r} high := ⟨r,by simp,c,mem_insert_self _ _,edge⟩
    have dec := ((ok _ _).mp actual).resolve_left highOff
    have incl : high ∩ cs = low ∩ cs := by
      ext y
      simp only [high,mem_inter,mem_insert]
      aesop
    have keep : (fun i => bit (tap i) low) = (fun i => bit (tap i) high) := by
      funext i
      obtain ⟨s,allowed,size⟩ := paid i
      exact propext (sameTap e d r s c _ edge removed sub allowed size linear)
    rw [incl,←keep,silent _ _ highOff] at dec
    have impossible : hit e {r} low := (ok _ _).mpr (Or.inr (by rwa [silent _ _ off]))
    obtain ⟨z,hz,y,hy,ey⟩ := impossible
    simp only [mem_singleton] at hz
    exact lowOff y hy (hz ▸ ey)
end PEqualNP.Outside.L_meta_9838.PrivateEndpoints
