import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_709_aux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
abbrev V := Fin 11
abbrev W := Finset V
abbrev Pair := W × W
def complete (X Y : Finset W) : Finset Pair :=
  (X ×ˢ Y).filter (fun p => Disjoint p.1 p.2)
def flip (p : Pair) : Pair := (p.1,p.2ᶜ)
theorem flip_flip (p : Pair) : flip (flip p) = p := by simp [flip]
theorem flip_inj : Function.Injective flip := fun _ _ h =>
  by simpa only [flip_flip] using congrArg flip h
theorem card_c (w : W) : wᶜ.card + w.card = 11 := by
 have h : w.card ≤ 11 := by simpa using Finset.card_le_univ w
 rw [Finset.card_compl]
 change 11 - w.card + w.card = 11
 omega
theorem sd_c (x y : W) : x \ yᶜ = x ∩ y := by ext; simp
theorem complete_bridge (k : Nat) :
 (∃ S : Finset Pair, (∀ p ∈ S, p.1.card = 4 ∧ p.2.card = 7 ∧ p.1 ⊆ p.2) ∧
 (∀ p ∈ S, ∀ q ∈ S, (p.1 \ q.2).card ≠ 1) ∧ k ≤ S.card) ↔
 (∃ X Y : Finset W, (∀ x ∈ X, x.card = 4) ∧ (∀ y ∈ Y, y.card = 4) ∧
 (∀ x ∈ X, ∀ y ∈ Y, (x ∩ y).card ≠ 1) ∧ k ≤ (complete X Y).card) := by
 classical
 constructor
 · rintro ⟨S,hs,hc,hk⟩
   let X := S.image Prod.fst
   let Y := S.image (fun p => p.2ᶜ)
   refine ⟨X,Y,?_,?_,?_,?_⟩
   · intro x hx
     obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
     exact (hs p hp).1
   · intro y hy
     obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
     have := card_c p.2
     have := (hs p hp).2.1
     omega
   · intro x hx y hy
     obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
     obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
     have h := hc p hp q hq
     change (p.1 ∩ q.2ᶜ).card ≠ 1
     have he : p.1 ∩ q.2ᶜ = p.1 \ q.2 := by ext i; simp
     rwa [he]
   · have sub : S.image flip ⊆ complete X Y := by
       intro p hp
       obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
       apply Finset.mem_filter.mpr
       refine ⟨?_,?_⟩
       · change (q.1,q.2ᶜ) ∈ X ×ˢ Y
         exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨q,hq,rfl⟩,
           Finset.mem_image.mpr ⟨q,hq,rfl⟩⟩
       change Disjoint q.1 q.2ᶜ
       exact Finset.disjoint_left.mpr (fun i hi hj => (Finset.mem_compl.mp hj) ((hs q hq).2.2 hi))
     have h := Finset.card_le_card sub
     rw [Finset.card_image_of_injective _ flip_inj] at h
     omega
 · rintro ⟨X,Y,hx,hy,hc,hk⟩
   refine ⟨(complete X Y).image flip,?_,?_,?_⟩
   · intro p hp
     obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hp
     obtain ⟨mem,hd⟩ := Finset.mem_filter.mp hab
     obtain ⟨ha,hb⟩ := Finset.mem_product.mp mem
     refine ⟨hx a ha,?_,?_⟩
     · change bᶜ.card = 7
       have := card_c b
       have := hy b hb
       omega
     · intro i hi
       exact Finset.mem_compl.mpr (fun h => Finset.disjoint_left.mp hd hi h)
   · intro p hp q hq
     obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hp
     obtain ⟨⟨c,d⟩,hcd,rfl⟩ := Finset.mem_image.mp hq
     change (a \ dᶜ).card ≠ 1
     rw [sd_c]
     exact hc a (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
       d (Finset.mem_product.mp (Finset.mem_filter.mp hcd).1).2
   · rwa [Finset.card_image_of_injective _ flip_inj]
def left : Finset W := {{0,1,2,3},{0,1,2,4},{0,1,3,4},{0,2,3,4},{1,2,3,4}}
def right : Finset W := {{5,6,7,8},{5,6,7,9},{5,6,7,10},{5,6,8,9},{5,6,8,10},{5,6,9,10},{5,7,8,9},{5,7,8,10},{5,7,9,10},{5,8,9,10},{6,7,8,9},{6,7,8,10},{6,7,9,10},{6,8,9,10},{7,8,9,10}}
def shore := left ∪ right
theorem control150 : ∃ S : Finset Pair, (∀ p ∈ S, p.1.card = 4 ∧ p.2.card = 7 ∧ p.1 ⊆ p.2) ∧
 (∀ p ∈ S, ∀ q ∈ S, (p.1 \ q.2).card ≠ 1) ∧ 150 ≤ S.card := by
 apply (complete_bridge 150).2
 have h : ∀ x ∈ shore, x.card = 4 := by decide
 exact ⟨shore,shore,h,h,by decide,by decide⟩
end PEqualNP.Outside.L_clb_709_aux
