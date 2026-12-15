import LedgerSplit

/-!
# Affine price for arbitrary changes of the site list

The demand-only version counts all misses. In the unrestricted
version prefetches are charged separately. The same constant is
necessary even for finite canonical starts and a stationary list.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Ledger
open Mouth.Pocket.Ten (rangeSize)
noncomputable section

def Moving (m q a K : Nat) :=
  ∀ s A n, Fits A m n → q*n≤a*charge s A n+K

def DemandPrice (m q a K : Nat) :=
  ∀ s A n, Fits A m n → Demand s A n → q*n≤a*failures s A n+K

def Tiny (m q a K : Nat) :=
  ∀ s, Canonical s → InkAtMost s 7 → ∀ A n, Fits A m n → Demand s A n →
    q*n≤a*failures s A n+K

variable {s : State} {A : Plan} {m n q a K : Nat}

theorem short (hc : Verified) (ha : Fits A m n) (hm : m+charge s A n≤18) :
    n≤cap (m+charge s A n) := by
  by_cases hp : 0<n
  · apply range hc hm
    exact Nat.le_trans (span _ _ _) (Nat.add_le_add_right (ha 0 hp) _)
  · omega

theorem full_fee (hc : Verified) (hm : m≤18) (ha : Fits A m (width m)) (s : State) :
    gain m≤charge s A (width m) := by
  have hu := (shelf_bounds hm).2
  unfold gain
  by_cases ht : m+charge s A (width m)≤shelf m
  · have he := short hc ha (Nat.le_trans ht hu)
    have hf := rows ht hu 7
    unfold width cap at *
    omega
  · omega

theorem moving_of_price (hc : Verified) (hm : m≤18)
    (hr : q*width m≤a*gain m) (hk : Price m q a K) : Moving m q a K := by
  intro s A n ha
  induction n using Nat.strongRecOn generalizing s A with
  | ind n ih =>
    by_cases hn : width m≤n
    · have h₀ : Fits A m (width m+(n-width m)) := by rwa [Nat.add_sub_of_le hn]
      have ht := ih (n-width m) (by unfold width at *;omega)
        (run s (width m)) (later A (width m)) (fits_right h₀)
      have hb := Nat.le_trans hr (Nat.mul_le_mul_left a (full_fee hc hm (fits_left h₀) s))
      have hh := Nat.mul_le_mul_left a (split_cost s A (width m) (n-width m))
      rw [Nat.add_sub_of_le hn,Nat.mul_add] at hh
      have ht' := Nat.mul_le_mul_left q (Nat.le_of_eq (Nat.add_sub_of_le hn).symm)
      rw [Nat.mul_add] at ht'
      omega
    · by_cases he : m+charge s A n≤shelf m
      · exact Nat.le_trans (Nat.mul_le_mul_left q
          (short hc ha (Nat.le_trans he (shelf_bounds hm).2))) (short_fee hm hr hk he)
      · have hv : gain m≤charge s A n := by unfold gain;omega
        exact Nat.le_trans (Nat.mul_le_mul_left q (Nat.le_of_not_ge hn))
          (Nat.le_trans hr (Nat.le_trans (Nat.mul_le_mul_left a hv) (Nat.le_add_right _ _)))

theorem demand_price (h : Moving m q a K) : DemandPrice m q a K := by
  intro t B l hb hd
  simpa only [charge,no_fee hd,Nat.add_zero] using h t B l hb

theorem tiny (h : DemandPrice m q a K) : Tiny m q a K :=
  fun t _ _ => h t

theorem needed (ht : Trials) (he : Corners) (hm : m≤18)
    (h : Tiny m q a K) : Price m q a K := by
  apply necessary ht he hm
  intro t hs hi B hb l
  have hh := h t hs hi (fun _ => B) l (fun _ _ => hb) (stationary _ _ _)
  rwa [stationary_cost] at hh

theorem sharp (hc : Verified) (ht : Trials) (he : Corners) (hm : m≤18)
    (hr : q*width m≤a*gain m) :
    (Moving m q a K ↔ offset m q a≤K) ∧
      (DemandPrice m q a K ↔ offset m q a≤K) ∧
      (Tiny m q a K ↔ offset m q a≤K) := by
  rw [←price_iff]
  have hb : Price m q a K → Moving m q a K := moving_of_price hc hm hr
  have hn : Tiny m q a K → Price m q a K := needed ht he hm
  exact ⟨⟨fun h => hn (tiny (demand_price h)),hb⟩,
    ⟨fun h => hn (tiny h),fun h => demand_price (hb h)⟩,
    ⟨hn,fun h => tiny (demand_price (hb h))⟩⟩

end
end LangtonsAnt.RangePower.Root.TraceBook.Ledger
