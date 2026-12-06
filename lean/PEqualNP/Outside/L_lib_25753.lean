import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25753_aux

abbrev Graph (n : ℕ) := Fin n → Fin n → Bool
def Sym {n : ℕ} (g : Graph n) := ∀ u v, g u v=g v u
def Loop {n : ℕ} (g : Graph n) := ∀ u, g u u=false
def Clique {n : ℕ} (g : Graph n) := ∃ f : Fin 4 → Fin n, ∀ i j, i≠j → g (f i) (f j)=true
def addE {n : ℕ} (g : Graph n) (a b : Fin n) : Graph n :=
  fun u v => if (u=a ∧ v=b) ∨ (u=b ∧ v=a) then true else g u v
abbrev Emb {n m : ℕ} (g : Graph n) (h : Graph m) (f : Fin n → Fin m) :=
  ∀ u v, g u v=true → h (f u) (f v)=true
def Transfer {n m : ℕ} (g : Graph n) (h : Graph m) (f : Fin n → Fin m) (a b : Fin n) :=
  ∀ u v, g u v=true → ¬(u=a ∧ v=b) → ¬(u=b ∧ v=a) → h (f u) (f v)=true

def BaseT (T : ℕ → (n : ℕ) → Graph n → Prop) :=
  ∀ n g, Sym g → Loop g → Clique g → T 0 n g
def JoinT (T : ℕ → (n : ℕ) → Graph n → Prop) :=
  ∀ (s t a b m : ℕ) (g₁ : Graph a) (g₂ : Graph b) (h : Graph m)
    (f₁ : Fin a → Fin m) (f₂ : Fin b → Fin m) (x₁ y₁ : Fin a) (x₂ y₂ : Fin b),
    T s a g₁ → T t b g₂ → Sym h → Loop h →
    g₁ x₁ y₁=true → g₂ x₂ y₂=true → f₁ x₁=f₂ x₂ →
    Transfer g₁ h f₁ x₁ y₁ → Transfer g₂ h f₂ x₂ y₂ →
    h (f₁ y₁) (f₂ y₂)=true → T (s+t+1) m h
def BaseU {m : ℕ} (U : ℕ → Graph m → Prop) :=
  ∀ g, Sym g → Loop g → Clique g → U 0 g
def RecU {m : ℕ} (U : ℕ → Graph m → Prop) :=
  ∀ s t g a b c, Sym g → Loop g → a≠b → b≠c → g a c=true →
    U s (addE g a b) → U t (addE g b c) → U (s+t+1) g
def MonU {m : ℕ} (U : ℕ → Graph m → Prop) :=
  ∀ s g h, U s g → Sym h → Loop h → Emb g h id → U s h
def JoinDer (s n : ℕ) (g : Graph n) :=
  ∀ T : ℕ → (a : ℕ) → Graph a → Prop, BaseT T → JoinT T → T s n g
def PatDer {n : ℕ} (s : ℕ) (g : Graph n) :=
  ∀ U : ℕ → Graph n → Prop, BaseU U → RecU U → MonU U → U s g

theorem add_sym {n : ℕ} {g : Graph n} (hg : Sym g) (a b : Fin n) : Sym (addE g a b) := by
  intro u v
  have h : ((u=a ∧ v=b) ∨ (u=b ∧ v=a)) ↔ ((v=a ∧ u=b) ∨ (v=b ∧ u=a)) := by tauto
  simp only [addE,h,hg u v]
theorem add_loop {n : ℕ} {g : Graph n} (hg : Loop g) {a b : Fin n} (hne : a≠b) :
    Loop (addE g a b) := by
  intro u
  have hn : ¬((u=a ∧ u=b) ∨ (u=b ∧ u=a)) := by
    rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
    · exact hne (h₁.symm.trans h₂)
    · exact hne (h₂.symm.trans h₁)
  simp [addE,hn,hg u]
theorem transfer_add {n m : ℕ} {g : Graph n} {h : Graph m} {f : Fin n → Fin m}
    {a b : Fin n} (ht : Transfer g h f a b) : Emb g (addE h (f a) (f b)) f := by
  intro u v he
  by_cases h₁ : u=a ∧ v=b
  · simp [addE,h₁.1,h₁.2]
  by_cases h₂ : u=b ∧ v=a
  · simp [addE,h₂.1,h₂.2]
  unfold addE
  split
  · rfl
  · exact ht u v he h₁ h₂
theorem add_transfer {n : ℕ} (g : Graph n) (a b : Fin n) : Transfer (addE g a b) g id a b := by
  intro u v he hu hv
  simpa [addE,hu,hv] using he
theorem hom_clique {n m : ℕ} {g : Graph n} {h : Graph m} {f : Fin n → Fin m}
    (he : Emb g h f) (hc : Clique g) : Clique h := by
  obtain ⟨a,ha⟩ := hc
  exact ⟨f ∘ a,fun i j hn => he _ _ (ha _ _ hn)⟩

theorem joins_hom {s n m : ℕ} {g : Graph n} {h : Graph m} (hg : JoinDer s n g)
    (hs : Sym h) (hl : Loop h) (f : Fin n → Fin m) (he : Emb g h f) : JoinDer s m h := by
  intro T hb hj
  let Q (s n : ℕ) (g : Graph n) :=
    Sym g ∧ Loop g ∧ ∀ m h, Sym h → Loop h → ∀ f : Fin n → Fin m, Emb g h f → T s m h
  have hqb : BaseT Q := by
    intro n g hS hL hC
    exact ⟨hS,hL,fun m h hs hl f he => hb m h hs hl (hom_clique he hC)⟩
  have hqj : JoinT Q := by
    intro s t a b n g₁ g₂ h f₁ f₂ x₁ y₁ x₂ y₂ q₁ q₂ hS hL e₁ e₂ ex tr₁ tr₂ ey
    refine ⟨hS,hL,?_⟩
    intro m g gs gl f hf
    apply hj s t a b m g₁ g₂ g (f ∘ f₁) (f ∘ f₂) x₁ y₁ x₂ y₂
    · exact q₁.2.2 a g₁ q₁.1 q₁.2.1 id (fun _ _ h => h)
    · exact q₂.2.2 b g₂ q₂.1 q₂.2.1 id (fun _ _ h => h)
    · exact gs
    · exact gl
    · exact e₁
    · exact e₂
    · exact congrArg f ex
    · exact fun u v h hn hn' => hf _ _ (tr₁ u v h hn hn')
    · exact fun u v h hn hn' => hf _ _ (tr₂ u v h hn hn')
    · exact hf _ _ ey
  exact (hg Q hqb hqj).2.2 _ _ hs hl f he

theorem pat_zero {n : ℕ} {g : Graph n} (hs : Sym g) (hl : Loop g) (hc : Clique g) :
    PatDer 0 g := fun U hb _ _ => hb g hs hl hc
theorem pat_step {n s t : ℕ} {g : Graph n} {a b c : Fin n} (hs : Sym g) (hl : Loop g)
    (h₁ : a≠b) (h₂ : b≠c) (hac : g a c=true)
    (p₁ : PatDer s (addE g a b)) (p₂ : PatDer t (addE g b c)) :
    PatDer (s+t+1) g := fun U hb hj hm => hj s t g a b c hs hl h₁ h₂ hac
      (p₁ U hb hj hm) (p₂ U hb hj hm)

theorem joins_to_pat {s n m : ℕ} {g : Graph n} {h : Graph m} (hg : JoinDer s n g)
    (hs : Sym h) (hl : Loop h) (f : Fin n → Fin m) (he : Emb g h f) :
    ∃ z ≤ s, PatDer z h := by
  let Q (s n : ℕ) (g : Graph n) :=
    ∀ h : Graph m, Sym h → Loop h → ∀ f : Fin n → Fin m, Emb g h f → ∃ z ≤ s, PatDer z h
  have hb : BaseT Q := by
    intro n g _ _ hC h hs hl f he
    exact ⟨0,le_rfl,pat_zero hs hl (hom_clique he hC)⟩
  have hj : JoinT Q := by
    intro s t n₁ n₂ n g₁ g₂ g f₁ f₂ x₁ y₁ x₂ y₂ h₁ h₂ gs gl e₁ e₂ ex tr₁ tr₂ ey
    intro h hs hl f he
    let a := f (f₁ y₁)
    let b := f (f₁ x₁)
    let c := f (f₂ y₂)
    have bx : f (f₂ x₂)=b := congrArg f ex.symm
    have hac : h a c=true := he _ _ ey
    have trA : Transfer g₁ h (f ∘ f₁) x₁ y₁ :=
      fun u v h hu hv => he _ _ (tr₁ u v h hu hv)
    have trB : Transfer g₂ h (f ∘ f₂) x₂ y₂ :=
      fun u v h hu hv => he _ _ (tr₂ u v h hu hv)
    have HA : Emb g₁ (addE h a b) (f ∘ f₁) := by
      have hA := transfer_add trA
      intro u v huv
      have H := hA u v huv
      simpa only [Function.comp_apply,addE,a,b,or_comm] using H
    have HB : Emb g₂ (addE h b c) (f ∘ f₂) := by
      have hB := transfer_add trB
      intro u v huv
      have H := hB u v huv
      simpa only [Function.comp_apply,addE,c,bx] using H
    have present {u v : Fin m} (e : h u v=true) : addE h u v=h := by
      funext i j
      unfold addE
      split
      · rename_i hCase
        rcases hCase with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact e.symm
        · exact (hs _ _).trans e |>.symm
      · rfl
    by_cases ab : a=b
    · have e : addE h b c=h := present (ab ▸ hac)
      rw [e] at HB
      obtain ⟨z,hz,hP⟩ := h₂ h hs hl _ HB
      exact ⟨z,by omega,hP⟩
    by_cases bc : b=c
    · have e : addE h a b=h := present (bc.symm ▸ hac)
      rw [e] at HA
      obtain ⟨z,hz,hP⟩ := h₁ h hs hl _ HA
      exact ⟨z,by omega,hP⟩
    obtain ⟨S,hS,hA⟩ := h₁ _ (add_sym hs a b) (add_loop hl ab) _ HA
    obtain ⟨T,hT,hB⟩ := h₂ _ (add_sym hs b c) (add_loop hl bc) _ HB
    exact ⟨S+T+1,by omega,pat_step hs hl ab bc hac hA hB⟩
  exact hg Q hb hj h hs hl f he

theorem pat_to_joins {s n : ℕ} {g : Graph n} (hg : PatDer s g) : JoinDer s n g := by
  let U (s : ℕ) (g : Graph n) := JoinDer s n g
  have hb : BaseU U := fun g hs hl hc T hBase _ => hBase n g hs hl hc
  have hm : MonU U := fun s g h hg hs hl he => joins_hom hg hs hl id he
  have hj : RecU U := by
    intro s t g a b c gs gl ab bc ac h₁ h₂ T tb tj
    exact tj s t n n n (addE g a b) (addE g b c) g id id b a b c (h₁ T tb tj) (h₂ T tb tj)
      gs gl (by simp [addE]) (by simp [addE]) rfl
      (fun u v h h₁ h₂ => add_transfer g a b u v h h₂ h₁) (add_transfer g b c) ac
  exact hg U hb hj hm

end PEqualNP.Outside.L_lib_25753_aux

theorem PEqualNP.Outside.L_lib_25753 :
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool), (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  ∀ s : ℕ,
  ((∃ s' : ℕ, s' ≤ s ∧ ∀ T : ℕ → (k : ℕ) → (Fin k → Fin k → Bool) → Prop,
      (∀ (k : ℕ) (g : Fin k → Fin k → Bool), (∀ u v, g u v = g v u) → (∀ u, g u u = false) →
          (∃ f : Fin 4 → Fin k, ∀ i j, i ≠ j → g (f i) (f j) = true) → T 0 k g) →
      (∀ (s1 s2 n1 n2 m : ℕ) (adj1 : Fin n1 → Fin n1 → Bool) (adj2 : Fin n2 → Fin n2 → Bool)
          (adjH : Fin m → Fin m → Bool) (f1 : Fin n1 → Fin m) (f2 : Fin n2 → Fin m)
          (x1 y1 : Fin n1) (x2 y2 : Fin n2),
          T s1 n1 adj1 → T s2 n2 adj2 →
          (∀ u v, adjH u v = adjH v u) → (∀ u, adjH u u = false) →
          adj1 x1 y1 = true → adj2 x2 y2 = true → f1 x1 = f2 x2 →
          (∀ u v, adj1 u v = true → ¬ (u = x1 ∧ v = y1) → ¬ (u = y1 ∧ v = x1) → adjH (f1 u) (f1 v) = true) →
          (∀ u v, adj2 u v = true → ¬ (u = x2 ∧ v = y2) → ¬ (u = y2 ∧ v = x2) → adjH (f2 u) (f2 v) = true) →
          adjH (f1 y1) (f2 y2) = true →
          T (s1 + s2 + 1) m adjH) →
      T s' n adj) ↔
   (∃ s' : ℕ, s' ≤ s ∧ ∀ U : ℕ → (Fin n → Fin n → Bool) → Prop,
      (∀ g : Fin n → Fin n → Bool, (∀ u v, g u v = g v u) → (∀ u, g u u = false) →
          (∃ f : Fin 4 → Fin n, ∀ i j, i ≠ j → g (f i) (f j) = true) → U 0 g) →
      (∀ (s1 s2 : ℕ) (g : Fin n → Fin n → Bool) (a b c : Fin n),
          (∀ u v, g u v = g v u) → (∀ u, g u u = false) → a ≠ b → b ≠ c → g a c = true →
          U s1 (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else g u v) →
          U s2 (fun u v => if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then true else g u v) →
          U (s1 + s2 + 1) g) →
      (∀ (s1 : ℕ) (g g' : Fin n → Fin n → Bool), U s1 g →
          (∀ u v, g' u v = g' v u) → (∀ u, g' u u = false) → (∀ u v, g u v = true → g' u v = true) → U s1 g') →
      U s' adj)) := by
  open PEqualNP.Outside.L_lib_25753_aux in
  intro n adj hs hl s
  change (∃ z ≤ s, JoinDer z n adj) ↔ (∃ z ≤ s, PatDer z adj)
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨t,ht,hP⟩ := joins_to_pat h hs hl id (fun _ _ h => h)
    exact ⟨t,ht.trans hz,hP⟩
  · rintro ⟨z,hz,h⟩
    exact ⟨z,hz,pat_to_joins h⟩
