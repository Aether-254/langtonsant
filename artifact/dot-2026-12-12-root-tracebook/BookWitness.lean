import BookPressure

/-!
# The second corner in the exact exterior prices

At four odd budgets it is possible to attain the next distinct-site
record while missing the chosen patch exactly once. These examples
are checked by direct simulation, separately from the adaptive scan.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook
open Picket.Time (Covers seen_cover)
open Phase (inside outside complement)

def misses (A : List Point) : Nat → State → Nat
  | 0,_ => 0
  | n+1,s => misses A n (step s) + if s.pos∈A then 0 else 1

def Corner (m : Nat) :=
  ∃ F A : List Point, F.length≤7 ∧ A.length≤m ∧
    misses A (cap (m+1)) (sample F)=1

def Corners := Corner 3 ∧ Corner 5 ∧ Corner 7 ∧ Corner 9

def Small (m q a K : Nat) :=
  ∀ s, Canonical s → InkAtMost s 7 → ∀ A : List Point, A.length≤m →
    ∀ n, q*n≤a*outside A s n+K

variable {m n a b q K : Nat} {s : State} {A : List Point}

theorem misses_eq (A : List Point) (n : Nat) (s : State) :
    misses A n s=outside A s n := by
  unfold outside
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [misses,Mouth.tally_step,ih]
    by_cases hp : s.pos∈A <;> simp [hp]

theorem second (he : Corners) (hm : hinge m ≠ 0) : Corner m ∧ hinge m=1 := by
  unfold hinge at *
  split
  · rename_i h
    refine ⟨?_,rfl⟩
    rcases h with rfl|rfl|rfl|rfl
    · exact he.1
    · exact he.2.1
    · exact he.2.2.1
    · exact he.2.2.2
  · rename_i h
    exact False.elim (hm (ite_eq_right h))

theorem necessary (ht : Trials) (he : Corners) (hm : m≤18) (h : Small m q a K) :
    Price m q a K := by
  obtain ⟨t,hs,hi,ha⟩ := lower ht hm (Nat.le_refl (chart m 7))
  have hz : outside (sites t (cap m)) t (cap m)=0 := Picket.Time.empty
    (fun i hu hn => hn (seen_cover t (cap m) i hu))
  have hr := h t hs hi (sites t (cap m)) ha (cap m)
  rw [hz,Nat.mul_zero,Nat.zero_add] at hr
  refine ⟨hr,?_⟩
  by_cases hl : hinge m=0
  · rwa [hl,Nat.add_zero,Nat.mul_zero,Nat.zero_add]
  obtain ⟨⟨F,B,hf,hb,h₁⟩,hh⟩ := second he hl
  rw [misses_eq] at h₁
  have hv := h (sample F) (sample_canonical _)
    ⟨F,hf,fun _ h₀ => of_decide_eq_true h₀⟩ B hb (cap (m+1))
  rw [hh]
  rwa [h₁] at hv

theorem exchange (s : State) (A : List Point) (n a b K : Nat) :
    a*inside A s n≤b*n+K ↔ (a-b)*n≤a*outside A s n+K := by
  have := congrArg (fun x => a*x) (complement A s n)
  rw [Nat.mul_add] at this
  rw [Nat.sub_mul]
  omega

theorem exact_line (hc : Verified) (ht : Trials) (he : Corners)
    (hm : m≤18) (hr : (a-b)*width m≤a*gain m) :
    Adaptive.Valid m a b K ↔ offset m (a-b) a≤K := by
  rw [←price_iff]
  constructor
  · intro h
    apply necessary ht he hm
    intro t _ _ B hb l
    exact (exchange _ _ _ _ _ _).mp (h t B hb l)
  · intro hk t B hb l
    exact (exchange _ _ _ _ _ _).mpr (pay hc hm hr hk hb t l)

theorem exact_debt (hc : Verified) (ht : Trials) (he : Corners)
    (hm : m≤18) (hr : q*width m≤a*gain m) :
    (∀ t B, B.length≤m → ∀ l, q*l≤a*outside B t l+K) ↔ offset m q a≤K := by
  rw [←price_iff]
  exact ⟨fun h => necessary ht he hm (fun t _ _ => h t),fun h t _ hb => pay hc hm hr h hb t⟩

theorem exact_small (hc : Verified) (ht : Trials) (he : Corners)
    (hm : m≤18) (hr : q*width m≤a*gain m) :
    Small m q a K ↔ offset m q a≤K := by
  rw [←price_iff]
  exact ⟨necessary ht he hm,fun h t _ _ _ hb => pay hc hm hr h hb t⟩

end LangtonsAnt.RangePower.Root.TraceBook
