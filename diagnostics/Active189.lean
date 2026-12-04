import PEqualNP.Defs

namespace PEqualNP.Outside.Normal189
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
abbrev L (V : Type) := KLine V

def dom (a b : L V) : Prop := ∀ s∈a, ∃ t∈b,t⊆s
theorem refl (a : L V) : dom a a := fun s h => ⟨s,h,fun _ e => e⟩
def keep (a : L V) (t : KTerm V) := a.filter (fun s => ¬ t⊆s)
def opp (t : KTerm V) := t.image (fun l => (l.1,!l.2))
def side (b : L V) (t : KTerm V) := b.filter (fun s => Disjoint s (opp t))

theorem keepDom {a a' : L V} {t : KTerm V} (h : dom a' a) : dom (keep a' t) (a.erase t) := by
 intro s hs
 obtain ⟨sa,ns⟩ := Finset.mem_filter.mp hs
 obtain ⟨r,hr,sub⟩ := h s sa
 exact ⟨r,Finset.mem_erase.mpr ⟨fun eq => ns (eq ▸ sub),hr⟩,sub⟩

theorem sideDom {b b' : L V} {t : KTerm V} (h : dom b' b) :
    dom (side b' t) (b \ t.image (fun l => ({(l.1,!l.2)} : KTerm V))) := by
 intro s hs
 obtain ⟨sb,dis⟩ := Finset.mem_filter.mp hs
 obtain ⟨r,hr,sub⟩ := h s sb
 refine ⟨r,Finset.mem_sdiff.mpr ⟨hr,?_⟩,sub⟩
 intro e
 obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp e
 have h1 : (l.1,!l.2) ∈ s := sub (Finset.mem_singleton_self _)
 have h2 : (l.1,!l.2) ∈ opp t := Finset.mem_image.mpr ⟨l,hl,rfl⟩
 exact Finset.disjoint_left.mp dis h1 h2

theorem unionDom {a a' b b' : L V} (h : dom a a') (k : dom b b') : dom (a∪b) (a'∪b') := by
 intro s hs
 rcases Finset.mem_union.mp hs with e|e
 · obtain ⟨t,ht,sub⟩ := h s e
   exact ⟨t,Finset.mem_union_left _ ht,sub⟩
 · obtain ⟨t,ht,sub⟩ := k s e
   exact ⟨t,Finset.mem_union_right _ ht,sub⟩


def active (a : L V) (t : KTerm V) : Prop := t.Nonempty ∧ ∃ s∈a,t⊆s

def antiActive (b : L V) (t : KTerm V) : Prop := ∃ s∈b, ¬Disjoint s (opp t)

theorem enlarge {a b c : L V} (h : dom a b) (bc : b⊆c) : dom a c := by
 intro s hs
 obtain ⟨t,ht,sub⟩ := h s hs
 exact ⟨t,bc ht,sub⟩

theorem inactiveKeep {a : L V} {t : KTerm V} (ne : t.Nonempty) (nh : ¬active a t) : keep a t=a := by
 apply Finset.ext
 intro s
 simp only [keep,Finset.mem_filter]
 exact ⟨And.left,fun hs => ⟨hs,fun sub => nh ⟨ne,s,hs,sub⟩⟩⟩

theorem inactiveSide {a : L V} {t : KTerm V} (nh : ¬antiActive a t) : side a t=a := by
 classical
 apply Finset.ext
 intro s
 simp only [side,Finset.mem_filter]
 refine ⟨And.left,fun hs => ⟨hs,?_⟩⟩
 by_contra hf
 exact nh ⟨s,hs,hf⟩

theorem joinStep {a b r x y : L V} (hx : dom x a) (hy : dom y b) (hr : IsResKAndIntro a b r)
    (wf : ∀ t∈r,t.card≤2) : dom x r ∨ dom y r ∨ ∃ (t u : KTerm V),
    active x t ∧ active y u ∧ (t∪u).card≤2 ∧ dom (keep x t ∪ keep y u ∪ {t∪u}) r := by
 classical
 obtain ⟨t,u,ht,hu,rfl⟩ := hr
 by_cases et : t=∅
 · right; left
   apply enlarge hy
   intro s hs
   by_cases e : s=u
   · subst s; simp [et]
   · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e,hs⟩))
 by_cases eu : u=∅
 · left
   apply enlarge hx
   intro s hs
   by_cases e : s=t
   · subst s; simp [eu]
   · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,hs⟩))
 by_cases ax : active x t
 · by_cases ay : active y u
   · exact .inr (.inr ⟨t,u,ax,ay,wf _ (by simp),unionDom (unionDom (keepDom hx) (keepDom hy)) (refl _)⟩)
   · right; left
     have hh : dom (keep y u) (b.erase u) := keepDom hy
     rw [inactiveKeep (Finset.nonempty_iff_ne_empty.mpr eu) ay] at hh
     exact enlarge hh (fun _ z => Finset.mem_union_left _ (Finset.mem_union_right _ z))
 · left
   have hh : dom (keep x t) (a.erase t) := keepDom hx
   rw [inactiveKeep (Finset.nonempty_iff_ne_empty.mpr et) ax] at hh
   exact enlarge hh (fun _ z => Finset.mem_union_left _ (Finset.mem_union_left _ z))

theorem cutStep {a b r x y : L V} (hx : dom x a) (hy : dom y b) (hr : IsResKCut a b r)
    (wf : ∀ t∈a,t.card≤2) : dom x r ∨ dom y r ∨ ∃ t : KTerm V,
    active x t ∧ antiActive y t ∧ t.card≤2 ∧ dom (keep x t ∪ side y t) r := by
 classical
 obtain ⟨t,ht,ne,all,rfl⟩ := hr
 by_cases ax : active x t
 · by_cases ay : antiActive y t
   · exact .inr (.inr ⟨t,ax,ay,wf _ ht,unionDom (keepDom hx) (sideDom hy)⟩)
   · right; left
     have hh := sideDom (t:=t) hy
     rw [inactiveSide ay] at hh
     exact enlarge hh (fun _ z => Finset.mem_union_right _ z)
 · left
   have hh := keepDom (t:=t) hx
   rw [inactiveKeep ne ax] at hh
   exact enlarge hh (fun _ z => Finset.mem_union_left _ z)

end PEqualNP.Outside.Normal189
