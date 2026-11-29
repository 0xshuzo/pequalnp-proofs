import PEqualNP.Defs
namespace SixPin9737
abbrev Term := Nat × Nat
def hits (T : List Term) (s : Finset Nat) : Bool :=
  T.any fun e => decide (e.1 ∈ s ∧ e.2 ∈ s)
def cell (a b c : Term) : Finset Nat := {a.1,a.2,b.1,b.2,c.1,c.2}
def smallCheck (E A B C : List Term) : Bool :=
  A.all fun a => B.all fun b => C.all fun c =>
    decide (5 < (cell a b c).card) || hits E (cell a b c)

theorem mono {T : List Term} {s t : Finset Nat} (h : s ⊆ t) (yes : hits T s = true) :
    hits T t = true := by
  obtain ⟨e,he,hv⟩ := List.any_eq_true.mp yes
  have hv' : e.1 ∈ s ∧ e.2 ∈ s := of_decide_eq_true hv
  exact List.any_eq_true.mpr ⟨e,he,decide_eq_true ⟨h hv'.1,h hv'.2⟩⟩

theorem fiveSound (E A B C : List Term) (ck : smallCheck E A B C = true)
    (s : Finset Nat) (budget : s.card ≤ 5)
    (aa : hits A s = true) (bb : hits B s = true) (cc : hits C s = true) :
    hits E s = true := by
  obtain ⟨a,ha,pa⟩ := List.any_eq_true.mp aa
  obtain ⟨b,hb,pb⟩ := List.any_eq_true.mp bb
  obtain ⟨c,hc,pc⟩ := List.any_eq_true.mp cc
  have xa : a.1 ∈ s ∧ a.2 ∈ s := of_decide_eq_true pa
  have xb : b.1 ∈ s ∧ b.2 ∈ s := of_decide_eq_true pb
  have xc : c.1 ∈ s ∧ c.2 ∈ s := of_decide_eq_true pc
  have sub : cell a b c ⊆ s := by
    intro v hv
    simp only [cell, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv|hv|hv|hv|hv|hv <;> subst v <;> tauto
  have small := le_trans (Finset.card_le_card sub) budget
  have z := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ck a ha) b hb) c hc
  have fee : ¬5 < (cell a b c).card := Nat.not_lt.mpr small
  apply mono sub
  simpa [fee] using z

theorem sixSound (E A B C : List Term)
    (probe : ∀ s : Finset Nat, s.card ≤ 6 → hits A s = true → hits B s = true →
      hits C s = true → hits E s = true)
    (s : Finset Nat) (aa : hits A s = true) (bb : hits B s = true)
    (cc : hits C s = true) : hits E s = true := by
  obtain ⟨a,ha,pa⟩ := List.any_eq_true.mp aa
  obtain ⟨b,hb,pb⟩ := List.any_eq_true.mp bb
  obtain ⟨c,hc,pc⟩ := List.any_eq_true.mp cc
  have xa : a.1 ∈ s ∧ a.2 ∈ s := of_decide_eq_true pa
  have xb : b.1 ∈ s ∧ b.2 ∈ s := of_decide_eq_true pb
  have xc : c.1 ∈ s ∧ c.2 ∈ s := of_decide_eq_true pc
  have sub : cell a b c ⊆ s := by
    intro v hv
    simp only [cell, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv|hv|hv|hv|hv|hv <;> subst v <;> tauto
  have size : (cell a b c).card ≤ 6 := by
    let xs : List Nat := [a.1,a.2,b.1,b.2,c.1,c.2]
    have count := List.toFinset_card_le xs
    simpa [cell,xs] using count
  refine mono sub (probe _ size ?_ ?_ ?_)
  · exact List.any_eq_true.mpr ⟨a,ha,decide_eq_true (by simp [cell])⟩
  · exact List.any_eq_true.mpr ⟨b,hb,decide_eq_true (by simp [cell])⟩
  · exact List.any_eq_true.mpr ⟨c,hc,decide_eq_true (by simp [cell])⟩

def edge : List Term := [(0,16),(0,22),(0,24),(1,13),(1,17),(1,23),(2,13),(2,14),(2,18),(2,24),(3,14),(3,15),(3,19),(4,13),(4,15),(4,16),(4,20),(5,14),(5,16),(5,17),(5,21),(6,15),(6,17),(6,18),(6,22),(7,16),(7,18),(7,19),(7,23),(8,17),(8,19),(8,20),(8,24),(9,18),(9,20),(9,21),(10,13),(10,19),(10,21),(10,22),(11,14),(11,20),(11,22),(11,23),(12,15),(12,21),(12,23),(12,24)]
def arm00 : List Term := [(1,16),(1,22),(1,24),(0,13),(0,17),(0,23)]
def arm01 : List Term := [(2,3),(18,14),(18,15),(18,19),(6,3),(7,3),(9,3)]
def arm02 : List Term := [(4,21),(5,20),(8,21),(10,20),(11,21),(12,20)]
def sample0 : Finset Nat := {0,3,5,6,13,20}
theorem five0 : ∀ s : Finset Nat, s.card ≤ 5 → hits arm00 s = true → hits arm01 s = true → hits arm02 s = true → hits edge s = true :=
  fiveSound edge arm00 arm01 arm02 (by decide +kernel)
theorem six0 : sample0.card = 6 ∧ hits arm00 sample0 = true ∧ hits arm01 sample0 = true ∧ hits arm02 sample0 = true ∧ hits edge sample0 = false := by decide +kernel
def arm10 : List Term := [(2,16),(2,22),(0,13),(0,14),(0,18)]
def arm11 : List Term := [(3,8),(4,8),(6,8),(15,17),(15,19),(15,20),(15,24),(12,8)]
def arm12 : List Term := [(1,21),(5,23),(7,21),(9,23),(10,23),(11,21)]
def sample1 : Finset Nat := {0,3,7,8,13,21}
theorem five1 : ∀ s : Finset Nat, s.card ≤ 5 → hits arm10 s = true → hits arm11 s = true → hits arm12 s = true → hits edge s = true :=
  fiveSound edge arm10 arm11 arm12 (by decide +kernel)
theorem six1 : sample1.card = 6 ∧ hits arm10 sample1 = true ∧ hits arm11 sample1 = true ∧ hits arm12 sample1 = true ∧ hits edge sample1 = false := by decide +kernel
def arm20 : List Term := [(13,16),(13,22),(13,24),(1,0),(2,0),(4,0),(10,0)]
def arm21 : List Term := [(7,14),(7,17),(7,21),(5,18),(5,19),(5,23)]
def arm22 : List Term := [(3,20),(6,20),(8,15),(9,15),(11,15),(12,20)]
def sample2 : Finset Nat := {0,1,7,8,14,15}
theorem five2 : ∀ s : Finset Nat, s.card ≤ 5 → hits arm20 s = true → hits arm21 s = true → hits arm22 s = true → hits edge s = true :=
  fiveSound edge arm20 arm21 arm22 (by decide +kernel)
theorem six2 : sample2.card = 6 ∧ hits arm20 sample2 = true ∧ hits arm21 sample2 = true ∧ hits arm22 sample2 = true ∧ hits edge sample2 = false := by decide +kernel
def arm30 : List Term := [(16,22),(16,24),(4,0),(5,0),(7,0)]
def arm31 : List Term := [(13,17),(13,23),(2,1),(4,1),(10,1)]
def arm32 : List Term := [(3,20),(6,20),(8,15),(9,15),(11,15),(12,20)]
def sample3 : Finset Nat := {0,1,2,5,8,15}
theorem five3 : ∀ s : Finset Nat, s.card ≤ 5 → hits arm30 s = true → hits arm31 s = true → hits arm32 s = true → hits edge s = true :=
  fiveSound edge arm30 arm31 arm32 (by decide +kernel)
theorem six3 : sample3.card = 6 ∧ hits arm30 sample3 = true ∧ hits arm31 sample3 = true ∧ hits arm32 sample3 = true ∧ hits edge sample3 = false := by decide +kernel
end SixPin9737
