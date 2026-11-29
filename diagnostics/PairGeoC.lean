import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_166.PairGeo
open PEqualNP.ProofComplexity
abbrev Cell := Fin 5 × Fin 4
abbrev Val := Cell → Bool
def safe (s t : Val) : Prop :=
  (∀ p : Fin 5, ∃ h : Fin 4, s (p,h)=true ∨ t (p,h)=true) ∧
  ∀ p q : Fin 5, p≠q → ∀ h : Fin 4,
    s (p,h)=false ∨ s (q,h)=false ∨ t (p,h)=false ∨ t (q,h)=false

def good (x : Cell) (s t : Val) : Prop :=
  (∀ z : Cell, z≠x → s z=t z) ∧ t x=true ∧ safe s t

def bits (m : Nat) : Val := fun (p,h) => m.testBit (4*p.val+h.val)
def pack (x y : Cell) (a b c d e f : Val) : Prop :=
  good x a b ∧ good x c d ∧ good y e f ∧
  (∀ z : Cell, e z = b z ∨ e z = d z) ∧ (∀ z : Cell, f z = b z ∨ f z = d z)

set_option maxHeartbeats 2500000 in
theorem aligned : pack (0,0) (1,0) (bits 541200) (bits 541201)
    (bits 540960) (bits 540961) (bits 541185) (bits 541201) := by
  unfold pack good safe
  repeat' apply And.intro
  all_goals first
    | (intro p q neq h; fin_cases p <;> fin_cases q <;> first | exact False.elim (neq rfl) | (fin_cases h <;> decide +kernel))
    | (intro p; fin_cases p <;> first | exact ⟨(0 : Fin 4),by decide⟩ | exact ⟨(1 : Fin 4),by decide⟩ | exact ⟨(2 : Fin 4),by decide⟩ | exact ⟨(3 : Fin 4),by decide⟩)
    | (intro ⟨p,h⟩; fin_cases p <;> fin_cases h <;> decide +kernel)
    | decide +kernel
set_option maxHeartbeats 2500000 in
theorem crossed : pack (0,0) (1,1) (bits 541200) (bits 541201)
    (bits 540960) (bits 540961) (bits 541185) (bits 541217) := by
  unfold pack good safe
  repeat' apply And.intro
  all_goals first
    | (intro p q neq h; fin_cases p <;> fin_cases q <;> first | exact False.elim (neq rfl) | (fin_cases h <;> decide +kernel))
    | (intro p; fin_cases p <;> first | exact ⟨(0 : Fin 4),by decide⟩ | exact ⟨(1 : Fin 4),by decide⟩ | exact ⟨(2 : Fin 4),by decide⟩ | exact ⟨(3 : Fin 4),by decide⟩)
    | (intro ⟨p,h⟩; fin_cases p <;> fin_cases h <;> decide +kernel)
    | decide +kernel

theorem safeApart {s t : Val} (hs : safe s t) {C : Clause Cell} (hc : C ∈ PHP 5 4)
    (a : ∀ l∈C,s l.1≠l.2) (b : ∀ l∈C,t l.1≠l.2) : False := by
  rcases hc with ⟨p,rfl⟩ | ⟨p,q,h,pq,rfl⟩
  · obtain ⟨h,z|z⟩ := hs.1 p
    · exact a ((p,h),true) (Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩) z
    · exact b ((p,h),true) (Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩) z
  · rcases hs.2 p q pq h with z|z|z|z
    · exact a ((p,h),false) (by simp) z
    · exact a ((q,h),false) (by simp) z
    · exact b ((p,h),false) (by simp) z
    · exact b ((q,h),false) (by simp) z

def move {A : Type} [DecidableEq A] (p q a b : A) :=
  (Equiv.swap p a).trans (Equiv.swap ((Equiv.swap p a) q) b)
theorem rows : ∀ p q : Fin 5, p≠q → move p q 0 1 p=0 ∧ move p q 0 1 q=1 := by decide
theorem cols : ∀ h k : Fin 4, h≠k → move h k 0 1 h=0 ∧ move h k 0 1 k=1 := by decide

def liftVal (r : Fin 5 ≃ Fin 5) (k : Fin 4 ≃ Fin 4) (a : Val) : Val :=
  fun z => a (r z.1,k z.2)

theorem safeLift {a b : Val} (ok : safe a b) (r : Fin 5 ≃ Fin 5) (k : Fin 4 ≃ Fin 4) :
    safe (liftVal r k a) (liftVal r k b) := by
  refine ⟨?_,?_⟩
  · intro p
    obtain ⟨j,z⟩ := ok.1 (r p)
    exact ⟨k.symm j,by simpa [liftVal] using z⟩
  · intro p q ne h
    exact ok.2 _ _ (fun eq => ne (r.injective eq)) (k h)

theorem goodLift {a b : Val} {x : Cell} (r : Fin 5 ≃ Fin 5) (k : Fin 4 ≃ Fin 4)
    (ok : good (r x.1,k x.2) a b) : good x (liftVal r k a) (liftVal r k b) := by
  refine ⟨?_,ok.2.1,safeLift ok.2.2 r k⟩
  intro z ne
  apply ok.1
  intro eq
  exact ne (Prod.ext (r.injective (congrArg Prod.fst eq)) (k.injective (congrArg Prod.snd eq)))

theorem transport {a b c d e f : Val} {x y X Y : Cell}
    (r : Fin 5 ≃ Fin 5) (k : Fin 4 ≃ Fin 4)
    (hx : (r x.1,k x.2)=X) (hy : (r y.1,k y.2)=Y) (ok : pack X Y a b c d e f) :
    ∃ a b c d e f, pack x y a b c d e f := by
  subst X
  subst Y
  obtain ⟨ga,gc,ge,ce,cf⟩ := ok
  exact ⟨_,_,_,_,_,_,goodLift r k ga,goodLift r k gc,goodLift r k ge,
    fun z => ce (r z.1,k z.2),fun z => cf (r z.1,k z.2)⟩

theorem anyPair (x y : Cell) (neq : x.1 ≠ y.1) :
    ∃ a b c d e f, pack x y a b c d e f := by
  obtain ⟨hr,hs⟩ := rows _ _ neq
  by_cases eq : x.2=y.2
  · apply transport (move x.1 y.1 0 1) (Equiv.swap x.2 0) (X:=(0,0)) (Y:=(1,0)) (ok:=aligned)
    · apply Prod.ext hr
      simp
    · apply Prod.ext hs
      rw [← eq]
      simp
  · obtain ⟨hc,hd⟩ := cols _ _ eq
    exact transport _ _ (Prod.ext hr hc) (Prod.ext hs hd) crossed

end PEqualNP.Outside.L_pcx_166.PairGeo
