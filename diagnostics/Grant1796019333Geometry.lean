import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17679
open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
abbrev Graph (n m : ℕ) := Finset (Fin n × Fin m)
abbrev inc {n m} (u : Fin (n+m)) (e : Fin n × Fin m) :=
  Fin.castAdd m e.1 = u ∨ Fin.natAdd n e.2 = u
def flags {n m} (E : Graph n m) (x : Fin (n+m) → Bool) :=
  decide (∃ e ∈ E, x (Fin.castAdd m e.1) = true ∧ x (Fin.natAdd n e.2) = true)
abbrev lin {n m} (E : Graph n m) := ∀ (a b : Fin n) (i j : Fin m), a≠b → i≠j →
  ¬ ((a,i)∈E ∧ (a,j)∈E ∧ (b,i)∈E ∧ (b,j)∈E)
abbrev star {n m} (E : Graph n m) (u : Fin (n+m)) := E.filter (inc u)
abbrev off {n m} (E : Graph n m) (u : Fin (n+m)) := E.filter (fun e => ¬inc u e)
abbrev leaf {n m} (E : Graph n m) := ∃ u, (star E u).card=1
abbrev high {n m} (E : Graph n m) := ∀ u v, u≠v → (star E u).card=1 →
  (∃ e∈E, inc u e ∧ inc v e) → 3≤(star E v).card
abbrev remnant {n m} (E : Graph n m) := ∀ u, (off E u).Nonempty
abbrev paid {n m} (E : Graph n m) (C : Circuit) := ∃ u, (star E u).Nonempty ∧
  ∃ D : Circuit, Monotone2 D ∧ circuitFun (n+m) D = flags (off E u) ∧
    D.size + (star E u).card + 1 ≤ C.size
def bump {n m} (e : Fin n × Fin m) : Fin (n+1) × Fin m := (e.1.succ,e.2)
def pad {n m} (E : Graph n m) : Graph (n+1) m := E.image bump
theorem bump_inj {n m} : Function.Injective (bump (n:=n) (m:=m)) := by
  intro a b h
  exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst h)) (congrArg Prod.snd h)
theorem pad_card {n m} (E : Graph n m) : (pad E).card=E.card :=
  Finset.card_image_of_injective _ bump_inj
def put {n m : Nat} (u : Fin (n+m)) : Fin ((n+1)+m) := ⟨u.val+1,by omega⟩
theorem put_inj {n m} : Function.Injective (put (n:=n) (m:=m)) := by
  intro a b h; apply Fin.ext; have eq := congrArg Fin.val h
  change a.val+1=b.val+1 at eq; omega
@[simp] theorem put_left {n m} (a : Fin n) : put (Fin.castAdd m a) = Fin.castAdd m a.succ := by
  apply Fin.ext; rfl
@[simp] theorem put_right {n m} (i : Fin m) : put (Fin.natAdd n i) = Fin.natAdd (n+1) i := by
  apply Fin.ext; change (n+i.val)+1=n+1+i.val; omega
theorem touch {n m} (u : Fin (n+m)) (e : Fin n × Fin m) : inc (put u) (bump e) ↔ inc u e := by
  change (Fin.castAdd m e.1.succ = put u ∨ Fin.natAdd (n+1) e.2 = put u) ↔ _
  rw [← put_left,← put_right]
  exact or_congr put_inj.eq_iff put_inj.eq_iff
theorem find_old {n m} {w : Fin ((n+1)+m)} {e : Fin n × Fin m} (ht : inc w (bump e)) :
    ∃ u : Fin (n+m), put u=w := by
  rcases ht with h|h
  · exact ⟨Fin.castAdd m e.1,(put_left _).trans h⟩
  · exact ⟨Fin.natAdd n e.2,(put_right _).trans h⟩
theorem star_eq {n m} (E : Graph n m) (u : Fin (n+m)) : star (pad E) (put u) = pad (star E u) := by
  ext e
  constructor
  · intro h
    obtain ⟨he,ht⟩ := mem_filter.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,(touch u a).mp ht⟩)
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp ha).1,(touch u a).mpr (mem_filter.mp ha).2⟩
theorem off_eq {n m} (E : Graph n m) (u : Fin (n+m)) : off (pad E) (put u) = pad (off E u) := by
  ext e
  constructor
  · intro h
    obtain ⟨he,ht⟩ := mem_filter.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,fun no => ht ((touch u a).mpr no)⟩)
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp ha).1,fun no => (mem_filter.mp ha).2 ((touch u a).mp no)⟩
theorem votes {n m} (E : Graph n m) (x : Fin ((n+1)+m) → Bool) :
    flags (pad E) x=flags E (x ∘ put) := by
  apply Bool.eq_iff_iff.mpr
  simp only [flags,decide_eq_true_eq]
  constructor
  · rintro ⟨_,he,hl,hr⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact ⟨a,ha,by simpa [Function.comp_def,bump] using hl,by simpa [Function.comp_def,bump] using hr⟩
  · rintro ⟨a,ha,hl,hr⟩
    exact ⟨bump a,mem_image_of_mem _ ha,by simpa [Function.comp_def,bump] using hl,by simpa [Function.comp_def,bump] using hr⟩
lemma pad_mem {n m} (E : Graph n m) (a : Fin n) (i : Fin m) : (a.succ,i)∈pad E ↔ (a,i)∈E := by
  constructor
  · intro h; obtain ⟨e,he,eq⟩ := mem_image.mp h
    have z : e=(a,i) := bump_inj eq
    simpa [z] using he
  · exact fun h => mem_image_of_mem (bump (n:=n) (m:=m)) h
lemma row0 {n m} (E : Graph n m) (i : Fin m) : (0,i)∉pad E := by
  intro h; obtain ⟨e,_,eq⟩ := mem_image.mp h
  exact Fin.succ_ne_zero _ (congrArg Prod.fst eq)
theorem pad_linear {n m} (E : Graph n m) (h : lin E) : lin (pad E) := by
  intro a b i j ab ij all
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    first | exact row0 E _ all.1 | exact row0 E _ all.2.2.1 |
      exact h _ _ _ _ (fun eq => ab (congrArg _ eq)) ij
        ⟨(pad_mem ..).mp all.1,(pad_mem ..).mp all.2.1,(pad_mem ..).mp all.2.2.1,(pad_mem ..).mp all.2.2.2⟩
theorem pad_leaf {n m} (E : Graph n m) (h : leaf E) : leaf (pad E) := by
  obtain ⟨u,h⟩ := h
  exact ⟨put u,by rw [star_eq,pad_card,h]⟩
theorem pad_high {n m} (E : Graph n m) (h : high E) : high (pad E) := by
  intro w v wv one hh
  obtain ⟨_,he,hw,hv⟩ := hh
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  obtain ⟨u,rfl⟩ := find_old hw
  obtain ⟨z,rfl⟩ := find_old hv
  rw [star_eq,pad_card] at one ⊢
  exact h u z (fun eq => wv (congrArg put eq)) one ⟨a,ha,(touch u a).mp hw,(touch z a).mp hv⟩
theorem pad_rem {n m} (E : Graph n m) (ne : E.Nonempty) (h : remnant E) : remnant (pad E) := by
  intro w
  by_cases old : ∃ u : Fin (n+m), put u=w
  · obtain ⟨u,rfl⟩ := old; rw [off_eq]
    obtain ⟨a,ha⟩ := h u
    exact ⟨bump a,mem_image_of_mem _ ha⟩
  · obtain ⟨a,ha⟩ := ne
    exact ⟨bump a,mem_filter.mpr ⟨mem_image_of_mem _ ha,fun t => old (find_old t)⟩⟩
end PEqualNP.Outside.L_meta_17679
