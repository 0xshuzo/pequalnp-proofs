import PEqualNP.Defs
namespace PEqualNP.Outside.HeawoodFalsePositives
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def edges : List Nat := [129,257,1025,130,514,8194,260,4100,8196,136,2056,4104,1040,2064,8208,544,1056,4128,320,576,2112]
def literal (a : Nat) := edges.any fun e => (a &&& e) == e
def extra : Array Nat := #[132,144,160,192,258,264,272,288,513,516,520,528,1026,1028,1032,1088,2049,2050,2052,2080,4097,4098,4112,4160,8193,8200,8224,8256]
def bad (i : Fin 28) := extra[i.val]!
def bank : Array (List Nat) := #[
[132,148,164,180,196,212,228,244,644,660,1156,1220,1668,2180,2212,2692,3204,3716],
[144,148,176,180,208,212,240,244,400,432,656,660,912,4240,4304,4496,4752,5008],
[160,164,176,180,224,228,240,244,416,432,2208,2212,2464,8352,8416,8608,10400,10656],
[192,196,208,212,224,228,240,244,1216,1220,4288,4304,5312,8384,8416,9408,12480,13504],
[258,266,274,282,290,298,306,314,1282,1290,2306,2338,3330,4354,4370,5378,6402,7426],
[264,266,280,282,296,298,312,314,776,792,1288,1290,1800,8456,8488,8968,9480,9992],
[272,274,280,282,304,306,312,314,400,432,784,792,912,4368,4370,4496,4880,5008],
[288,290,296,298,304,306,312,314,416,432,2336,2338,2464,8480,8488,8608,10528,10656],
[513,517,521,525,529,533,537,541,2561,2565,4609,4625,6657,8705,8713,10753,12801,14849],
[516,517,524,525,532,533,540,541,644,660,1540,1548,1668,2564,2565,2692,3588,3716],
[520,521,524,525,536,537,540,541,776,792,1544,1548,1800,8712,8713,8968,9736,9992],
[528,529,532,533,536,537,540,541,656,660,784,792,912,4624,4625,4752,4880,5008],
[1026,1030,1034,1038,1090,1094,1098,1102,1282,1290,3074,3078,3330,5122,5186,5378,7170,7426],
[1028,1030,1036,1038,1092,1094,1100,1102,1156,1220,1540,1548,1668,3076,3078,3204,3588,3716],
[1032,1034,1036,1038,1096,1098,1100,1102,1288,1290,1544,1548,1800,9224,9288,9480,9736,9992],
[1088,1090,1092,1094,1096,1098,1100,1102,1216,1220,5184,5186,5312,9280,9288,9408,13376,13504],
[2049,2051,2053,2055,2081,2083,2085,2087,2561,2565,6145,6147,6657,10241,10273,10753,14337,14849],
[2050,2051,2054,2055,2082,2083,2086,2087,2306,2338,3074,3078,3330,6146,6147,6402,7170,7426],
[2052,2053,2054,2055,2084,2085,2086,2087,2180,2212,2564,2565,2692,3076,3078,3204,3588,3716],
[2080,2081,2082,2083,2084,2085,2086,2087,2208,2212,2336,2338,2464,10272,10273,10400,10528,10656],
[4097,4099,4113,4115,4161,4163,4177,4179,4609,4625,6145,6147,6657,12289,12353,12801,14337,14849],
[4098,4099,4114,4115,4162,4163,4178,4179,4354,4370,5122,5186,5378,6146,6147,6402,7170,7426],
[4112,4113,4114,4115,4176,4177,4178,4179,4240,4304,4368,4370,4496,4624,4625,4752,4880,5008],
[4160,4161,4162,4163,4176,4177,4178,4179,4288,4304,5184,5186,5312,12352,12353,12480,13376,13504],
[8193,8201,8225,8233,8257,8265,8289,8297,8705,8713,10241,10273,10753,12289,12353,12801,14337,14849],
[8200,8201,8232,8233,8264,8265,8296,8297,8456,8488,8712,8713,8968,9224,9288,9480,9736,9992],
[8224,8225,8232,8233,8288,8289,8296,8297,8352,8416,8480,8488,8608,10272,10273,10400,10528,10656],
[8256,8257,8264,8265,8288,8289,8296,8297,8384,8416,9280,9288,9408,12352,12353,12480,13376,13504]]
def fiber (i : Fin 28) : Finset Nat := bank[i.val]!.toFinset

theorem valid : ∀ i : Fin 28, ∀ a ∈ fiber i,
    a < 16384 ∧ literal a = false ∧ a &&& bad i = bad i := by decide +kernel

theorem each_eighteen : ∀ i : Fin 28, (fiber i).card = 18 := by decide +kernel

theorem pair_card : ∀ i j : Fin 28, bad i &&& bad j = 0 →
    35 ≤ (fiber i ∪ fiber j).card := by decide +kernel

/-- Any Boolean network accepting two disjoint additional point-line pairs together
with every superset makes at least 35 false positives on the original literal cube. -/
theorem two_errors_cost (T : Nat → Bool) (i j : Fin 28) (dis : bad i &&& bad j = 0)
    (yes : ∀ a, a < 16384 → a &&& bad i = bad i ∨ a &&& bad j = bad j → T a = true) :
    35 ≤ ((Finset.range 16384).filter (fun a => literal a = false ∧ T a = true)).card := by
  apply (pair_card i j dis).trans
  apply Finset.card_le_card
  intro a ha
  rcases Finset.mem_union.mp ha with h | h
  · obtain ⟨lt,off,inside⟩ := valid i a h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,off,yes a lt (Or.inl inside)⟩
  · obtain ⟨lt,off,inside⟩ := valid j a h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,off,yes a lt (Or.inr inside)⟩

/-- A monotone correction on an upward-closed trigger needs only the indicated
positive unions and the maximally negative rows on which the supergraph fires. -/
theorem correction_rows {α : Type*} (F A G H : Set α → Prop)
    (hf : Monotone F) (ha : Monotone A) (hg : Monotone G) (hh : Monotone H)
    (sub : ∀ x, F x → G x) (bad : ∀ x, G x → ¬ F x → A x)
    (edges triggers negatives : Set (Set α))
    (emin : ∀ x, F x → ∃ e ∈ edges, e ⊆ x)
    (amin : ∀ x, A x → ∃ b ∈ triggers, b ⊆ x)
    (nmax : ∀ x, ¬F x → ∃ m ∈ negatives, x ⊆ m)
    (se : ∀ e ∈ edges, F e) (sa : ∀ b ∈ triggers, A b) (sn : ∀ m ∈ negatives, ¬F m) :
    (∀ x, F x ↔ G x ∧ (¬A x ∨ H x)) ↔
    (∀ e ∈ edges, ∀ b ∈ triggers, H (e ∪ b)) ∧ (∀ m ∈ negatives, G m → ¬H m) := by
  classical
  constructor
  · intro eqn
    constructor
    · intro e he b hb
      have fx : F (e ∪ b) := hf Set.subset_union_left (se e he)
      have ax : A (e ∪ b) := ha Set.subset_union_right (sa b hb)
      exact ((eqn _).mp fx).2.resolve_left (fun hn => hn ax)
    · intro m hm gm hmH
      exact sn m hm ((eqn _).mpr ⟨gm,Or.inr hmH⟩)
  · rintro ⟨pos,neg⟩ x
    constructor
    · intro fx
      refine ⟨sub x fx,?_⟩
      by_cases ax : A x
      · obtain ⟨e,he,ex⟩ := emin x fx
        obtain ⟨b,hb,bx⟩ := amin x ax
        exact Or.inr (hh (Set.union_subset ex bx) (pos e he b hb))
      · exact Or.inl ax
    · rintro ⟨gx,h⟩
      by_contra nf
      obtain ⟨m,hm,xm⟩ := nmax x nf
      exact neg m hm (hg xm gx) (hh xm (h.resolve_left (fun hn => hn (bad x gx nf))))
end PEqualNP.Outside.HeawoodFalsePositives
