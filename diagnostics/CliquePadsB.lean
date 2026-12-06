import PEqualNP.Defs
namespace PEqualNP.Outside.CliquePads171441
open Equiv Equiv.Perm
variable {α : Type} [Fintype α] [DecidableEq α]
def clique (R : α → α → Prop) (K : Finset α) := ∀ x∈K, ∀ y∈K, x≠y → R x y
def hasK (R : α → α → Prop) (k : Nat) := ∃ K : Finset α, K.card=k ∧ clique R K
-- U depends only on |T|. Its vertices are positions inside an ordinary circuit copy.
def pad (R : α → α → Prop) (B U T : Finset α) (x y : α) :=
  if x∈B then x∈U ∧ (if y∈B then y∈U else ∀ t∈T, R t y)
  else if y∈B then y∈U ∧ ∀ t∈T, R x t else R x y
private theorem rename {B U T : Finset α} (hu : U⊆B) (ht : T⊆B) (hc : U.card=T.card) :
    ∃ p : Perm α, (∀ x, x∉B → p x=x) ∧ ∀ x, p x∈T ↔ x∈U := by
  classical
  let A := U.subtype (·∈B)
  let D := T.subtype (·∈B)
  have fc {X : Finset α} (h : X⊆B) : X.filter (·∈B) = X := by ext x; simp only [Finset.mem_filter]; exact ⟨And.left,fun m=>⟨m,h m⟩⟩
  have eq : A.card=D.card := by simp only [A,D,Finset.card_subtype,fc hu,fc ht,hc]
  let e : ↥A ≃ ↥D := Finset.equivOfCardEq eq
  let q := e.extendSubtype
  let p := Perm.ofSubtype q
  have fix (x : α) (h : x∉B) : p x=x := ofSubtype_apply_of_not_mem q h
  refine ⟨p,fix,?_⟩
  intro x
  by_cases hx : x∈B
  · let y : ↥B := ⟨x,hx⟩
    change ofSubtype q y.val ∈ T ↔ y.val ∈ U
    rw [ofSubtype_apply_coe]
    rw [← Finset.mem_subtype (p := (· ∈ B)) (a := q y), ← Finset.mem_subtype (p := (· ∈ B)) (a := y)]
    change e.extendSubtype y ∈ D ↔ y ∈ A
    by_cases hy : y ∈ A
    · rw [extendSubtype_apply_of_mem e y hy]
      exact iff_of_true (e ⟨y,hy⟩).property hy
    · rw [extendSubtype_apply_of_not_mem e y hy]
      exact iff_of_false (e.toCompl ⟨y,hy⟩).property hy
  · rw [fix x hx]; exact iff_of_false (fun h=>hx (ht h)) (fun h=>hx (hu h))
private theorem mapped {R Q : α → α → Prop} {K : Finset α} (p : Perm α)
    (h : ∀ x∈K, ∀ y∈K, x≠y → Q x y → R (p x) (p y)) (good : clique Q K) : clique R (K.image p) := by
  intro a ha b hb ne
  obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp hb
  subst a
  subst b
  have n : x≠y := fun e => ne (congrArg p e)
  exact h x hx y hy n (good x hx y hy n)

theorem paddedClique (R : α → α → Prop) (B : Finset α) (k : Nat) (slot : Nat → Finset α)
    (sh : ∀ j, j≤B.card → (slot j).card=j ∧ slot j⊆B) :
    hasK R k ↔ ∃ T⊆B, clique R T ∧ hasK (pad R B (slot T.card) T) k := by
  classical
  constructor
  · rintro ⟨K,card,edges⟩
    let T := K ∩ B
    have tB : T⊆B := Finset.inter_subset_right
    have tK : T⊆K := Finset.inter_subset_left
    let U := slot T.card
    obtain ⟨uc,uB⟩ := sh T.card (Finset.card_le_card tB)
    obtain ⟨p,fix,mem⟩ := rename (U:=U) uB tB uc
    have keep {x : α} (h : x∈B) : p x∈B := by
      by_contra off
      have e := p.injective (fix (p x) off)
      exact off (e.symm ▸ h)
    have isSlot (x : α) (b : x∈B) (g : p x∈K) : x∈U := (mem x).mp (Finset.mem_inter.mpr ⟨g,keep b⟩)
    let L := K.image p.symm
    have inK {x : α} (g : x∈L) : p x∈K := by
      obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp g
      rw [←eq,p.apply_symm_apply]; exact ha
    refine ⟨T,tB,(fun x hx y hy ne=>edges x (tK hx) y (tK hy) ne),L,?_,?_⟩
    · simpa [L,Finset.card_image_of_injective _ p.symm.injective] using card
    · intro x hx y hy ne
      have gx := inK hx
      have gy := inK hy
      by_cases bx : x∈B <;> by_cases byy : y∈B
      · simpa [pad,bx,byy] using And.intro (isSlot x bx gx) (isSlot y byy gy)
      · rw [fix y byy] at gy
        simp only [pad,if_pos bx,if_neg byy]
        refine ⟨isSlot x bx gx,?_⟩
        intro t ht; exact edges t (tK ht) y gy (fun eq=>byy (eq ▸ tB ht))
      · rw [fix x bx] at gx
        simp only [pad,if_neg bx,if_pos byy]
        refine ⟨isSlot y byy gy,?_⟩
        intro t ht; exact edges x gx t (tK ht) (fun eq=>bx (eq.symm ▸ tB ht))
      · simpa [pad,bx,byy,fix x bx,fix y byy] using edges (p x) gx (p y) gy (p.injective.ne ne)
  · rintro ⟨T,tB,et,K,card,edges⟩
    obtain ⟨uc,uB⟩ := sh T.card (Finset.card_le_card tB)
    obtain ⟨p,fix,mem⟩ := rename uB tB uc
    refine ⟨K.image p,by simpa [Finset.card_image_of_injective _ p.injective] using card,mapped p ?_ edges⟩
    intro x _ y _ ne edge
    by_cases bx : x∈B <;> by_cases byy : y∈B <;> simp [pad,bx,byy] at edge
    · exact et _ ((mem x).mpr edge.1) _ ((mem y).mpr edge.2) (p.injective.ne ne)
    · rw [fix y byy]; exact edge.2 _ ((mem x).mpr edge.1)
    · rw [fix x bx]; exact edge.2 _ ((mem y).mpr edge.1)
    · simpa only [fix x bx,fix y byy] using edge

theorem fixedSlots (B : Finset α) : ∃ slot : Nat → Finset α, ∀ j, j≤B.card → (slot j).card=j ∧ slot j⊆B := by
  classical
  let slot (j : Nat) := if h : j≤B.card then (Finset.exists_subset_card_eq h).choose else ∅
  refine ⟨slot,?_⟩
  intro j h
  have spec := (Finset.exists_subset_card_eq h).choose_spec
  simpa [slot,h] using And.intro spec.2 spec.1
def graph {N} (y : Fin (N*(N-1)/2) → Bool) (x z : Fin N) : Prop :=
  (List.ofFn y).getD (UniformTemplate.pairIdx x.val z.val) false = true
theorem physical {N k} (B : Finset (Fin N)) (y : Fin (N*(N-1)/2) → Bool) :
    ∃ slot : Nat → Finset (Fin N), (∀ j, j≤B.card → (slot j).card=j ∧ slot j⊆B) ∧
    ((∃ K : Finset (Fin N), K.card=k ∧ ∀ i∈K, ∀ j∈K, i<j →
        (List.ofFn y).getD (UniformTemplate.pairIdx i.val j.val) false = true) ↔
      ∃ T⊆B, clique (graph y) T ∧ hasK (pad (graph y) B (slot T.card) T) k) := by
  obtain ⟨slot,hs⟩ := fixedSlots B
  refine ⟨slot,hs,Iff.trans ?_ (paddedClique (graph y) B k slot hs)⟩
  constructor
  · rintro ⟨K,c,h⟩
    refine ⟨K,c,?_⟩
    intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with l|l
    · exact h i hi j hj l
    · have e := h j hj i hi l
      simpa only [graph,UniformTemplate.pairIdx,min_comm j.val i.val,max_comm j.val i.val] using e
  · rintro ⟨K,c,h⟩
    exact ⟨K,c,fun i hi j hj lt => h i hi j hj lt.ne⟩

end PEqualNP.Outside.CliquePads171441
