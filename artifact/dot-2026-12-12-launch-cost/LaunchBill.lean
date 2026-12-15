import LaunchSeed

/-!
# Exact four-coordinate prices of all 22 positive-delay phases

The prices use black cardinalities and head-centered Chebyshev
radii at t and at t+1, in that order. All four minima for a given
phase are attained by one and the same orbit.
-/
namespace LangtonsAnt.Onset.Cost

def tariff : Nat → Caps
  | 2 => ⟨15,6,14,5⟩
  | 7 => ⟨15,6,14,6⟩
  | 23 => ⟨14,6,13,6⟩
  | 24 => ⟨13,7,14,6⟩
  | 25 => ⟨14,7,15,7⟩
  | 26 => ⟨16,6,15,7⟩
  | 27 => ⟨15,6,16,6⟩
  | 28 => ⟨16,5,17,6⟩
  | 29 => ⟨18,5,17,5⟩
  | 30 => ⟨17,4,18,5⟩
  | 33 => ⟨16,4,17,4⟩
  | 34 => ⟨17,5,18,4⟩
  | 35 => ⟨19,5,18,5⟩
  | 36 => ⟨19,6,18,5⟩
  | 37 => ⟨19,6,18,6⟩
  | 44 => ⟨18,5,19,4⟩
  | 55 => ⟨20,7,19,7⟩
  | 96 => ⟨16,5,15,4⟩
  | 97 => ⟨16,5,15,5⟩
  | 101 => ⟨15,5,14,5⟩
  | 102 => ⟨14,6,15,5⟩
  | 103 => ⟨15,6,16,6⟩
  | _ => ⟨0,0,0,0⟩

def Exact (l : List Point) (p : Point) (m r : Nat) :=
  l.length=m ∧ (∀ q ∈ l, Near p q r) ∧ ¬ (∀ q ∈ l, Near p q (r-1))

instance (l : List Point) (p : Point) (m r : Nat) : Decidable (Exact l p m r) := by
  unfold Exact;infer_instance

def Quote (i : Nat) (a : Caps) :=
  Exact (front i) (dial i) a.m₀ a.r₀ ∧ Exact (mask i) (dial (i+1)) a.m₁ a.r₁

instance (i : Nat) (a : Caps) : Decidable (Quote i a) := by unfold Quote;infer_instance

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
theorem bill : ∀ g ∈ delays, Quote (103-g) (tariff g) := by decide +kernel

def Permits (a b : Caps) : Prop :=
  a.m₀≤b.m₀ ∧ a.r₀≤b.r₀ ∧ a.m₁≤b.m₁ ∧ a.r₁≤b.r₁

instance (a b : Caps) : Decidable (Permits a b) := by unfold Permits;infer_instance

theorem within_iff {l : List Point} {p : Point} {m r : Nat} (h : Exact l p m r)
    (M R : Nat) : Within l p M R ↔ m≤M ∧ r≤R := by
  obtain ⟨he,hr,hb⟩ := h
  rw [Within,he]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,Nat.le_of_not_gt ?_⟩
    intro hu
    apply hb
    intro q hq
    have := b q hq
    unfold Near at this ⊢
    omega
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    intro q hq
    have := hr q hq
    unfold Near at this ⊢
    omega

theorem allowances {g : Nat} (hg : g ∈ delays) (b : Caps) :
    Allows (103-g) b ↔ Permits (tariff g) b := by
  obtain ⟨a,c⟩ := bill g hg
  rw [Allows,within_iff a,within_iff c,Permits,and_assoc]

theorem classification (t g : Nat) (b : Caps) :
    Achieved t g b ↔ g ∈ delays ∧ Permits (tariff g) b := by
  rw [possible]
  constructor
  · exact fun h => ⟨h.1,(allowances h.1 b).mp h.2⟩
  · exact fun h => ⟨h.1,(allowances h.1 b).mpr h.2⟩

theorem tight (t : Nat) {g : Nat} (hg : g ∈ delays) : Achieved t g (tariff g) :=
  (classification t g _).mpr ⟨hg,by unfold Permits;omega⟩

theorem dominates {s : State} {t g : Nat} {b : Caps}
    (hp : Physical s (t+1)) (hc : Canonical s (t+1+g)) (hm : Meets s t b) :
    g ∈ delays ∧ Permits (tariff g) b := by
  obtain ⟨hg,a⟩ := forced hp hc hm
  exact ⟨hg,(allowances hg _).mp a⟩

end LangtonsAnt.Onset.Cost
