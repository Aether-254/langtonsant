import ActiveWitness
import ActiveSight

/-!
# A negative test using one common right endpoint

At lag j<n we inspect n−j reads, so the final lag inspects
one read, and no lag looks beyond the given word. All bit
strings are allowed as input to the builder of finite boards.
The tests use the resulting boards, not the unchecked strings.
-/
namespace LangtonsAnt.Bilateral.Active.FullTest
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Uniform Optimum Plateau Sentry

variable {s : State} {k K h b i j n m z P : Nat} {w : List Bool}

def Seen (s : State) (k b n : Nat) :=
  ∀ j, j<n → FitsCap (run s (b+j)) k (n-j)

def blocked (k n : Nat) :=
  (Focus.book n).all (fun w => !(Sight.test (Trace.source w) k n n))

theorem seen :
    Seen s k b n ↔ Sight.test (run s b) k n n=true := by
  rw [Sight.test_iff]
  unfold Seen Tests
  constructor
  · intro he j hj
    rw [← run_add,Nat.min_eq_right (Nat.sub_le n j)]
    exact he j hj
  · intro he j hj
    have hh := he j hj
    rwa [← run_add,Nat.min_eq_right (Nat.sub_le n j)] at hh

theorem blocked_iff :
    blocked k n=true ↔ ∀ s, Sight.test s k n n≠true := by
  simp only [blocked,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · intro hm s hs
    obtain ⟨u,hu,he⟩ := Trace.catalog s n
    rw [Sight.same_test he] at hs
    exact hm u hu hs
  · exact fun hm _ _ => hm _

end LangtonsAnt.Bilateral.Active.FullTest

/-!
# Arbitrary sources, all start times, or just finite boards

Even the restricted version at time zero on finite boards gives
the same Boolean answer. The empty word always passes its tests.
-/
namespace LangtonsAnt.Bilateral.Active.FullTest
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Uniform Optimum Plateau Sentry

variable {s : State} {k K h b i j n m z P : Nat} {w : List Bool}

theorem all_starts :
    blocked k n=true ↔ ∀ s b, ¬Seen s k b n := by
  rw [blocked_iff]
  constructor
  · exact fun h s b he => h _ (seen.mp he)
  · intro h s hs
    exact h s 0 (seen.mpr hs)

theorem finite :
    blocked k n=true ↔ ∀ s, FiniteSupport s.board → ¬Seen s k 0 n := by
  constructor
  · exact fun hb s _ => all_starts.mp hb s 0
  · intro hm
    apply blocked_iff.mpr
    intro s hs
    obtain ⟨u,_,he⟩ := Trace.catalog s n
    rw [Sight.same_test he] at hs
    exact hm _ (Trace.finite u) (seen.mpr hs)

theorem zero (k : Nat) : blocked k 0=false := by
  apply Bool.eq_false_iff.mpr
  intro hb
  exact all_starts.mp hb (Trace.source []) 0 (fun _ hj => False.elim (Nat.not_lt_zero _ hj))

end LangtonsAnt.Bilateral.Active.FullTest

/-!
# A shorter horizon or a larger cap only helps a window pass
-/
namespace LangtonsAnt.Bilateral.Active.FullTest
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Uniform Optimum Plateau Sentry

variable {s : State} {k K h b i j n m z P : Nat} {w : List Bool}

theorem Seen.relax (he : Seen s k b n) (hh : k≤h) (hm : m≤n) :
    Seen s h b m := by
  intro i hi
  have hc := (he i (Nat.lt_of_lt_of_le hi hm)).cut (Nat.sub_le_sub_right hm i)
  exact Nat.le_trans hc hh

theorem later (hb : blocked k n=true) (hh : h≤k) (hm : n≤m) :
    blocked h m=true :=
  all_starts.mpr fun s b he => all_starts.mp hb s b (he.relax hh hm)

theorem excludes (hb : blocked k n=true) :
    ∀ s b, ¬Block s k b n := by
  intro s b hh
  apply all_starts.mp hb s b
  intro j hj
  exact of_cap (hh (b+j) (Nat.le_add_right _ _) (Nat.add_lt_add_left hj b)) _

end LangtonsAnt.Bilateral.Active.FullTest

/-!
# The negative branch succeeds precisely below saturation

A single bad horizon precludes every longer horizon. No claim
is made about how soon it is found by search.
-/
namespace LangtonsAnt.Bilateral.Active.FullTest
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Uniform Optimum Plateau Sentry

variable {s : State} {k K h b i j n m z P : Nat} {w : List Bool}

theorem level (f : Threshold.First K) (k : Nat) : Threshold.Full k ↔ K≤k := by
  constructor
  · rintro ⟨P,hP⟩
    exact (Threshold.full_iff f hP).mp rfl
  · intro h
    obtain ⟨z,P,hp⟩ := exists_best k
    exact ⟨P,by rwa [(Threshold.full_iff f hp).mpr h] at hp⟩

theorem closed (f : Threshold.First K) :
    (∃ n, blocked k n=true) ↔ k<K := by
  constructor
  · rintro ⟨n,hn⟩
    apply Nat.lt_of_not_ge
    intro hk
    obtain ⟨s,hs⟩ := (Sight.visible_threshold f k).mpr hk n n
    exact blocked_iff.mp hn s (Sight.test_iff.mpr hs)
  · intro hk
    obtain ⟨n,_,hn⟩ := Sight.none_below f hk
    exact ⟨n,blocked_iff.mpr fun s hs => hn s n (Nat.le_refl _) (Sight.test_iff.mp hs)⟩

theorem below (k : Nat) : (∃ n, blocked k n=true) ↔ ¬Threshold.Full k := by
  obtain ⟨K,f,_⟩ := Threshold.first
  rw [closed f,level f]
  omega

end LangtonsAnt.Bilateral.Active.FullTest

/-!
# The opposite certificate is one actual all-low period

The word itself is retained. Its verified seed gives a concrete
finite example valid forever, not just through the tested horizon.
-/
namespace LangtonsAnt.Bilateral.Active.FullTest
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Uniform Optimum Plateau Sentry

variable {s : State} {k K h b i j n m z P : Nat} {w : List Bool}

def permit (k : Nat) (w : List Bool) := Witness.check k w.length w

theorem actual (h : permit k w=true) :
    let r := (Lasso.seed [] w).toState
    0<w.length ∧ (∃ v, v≠(0,0) ∧ HighwayFrom r 0 w.length v) ∧ Forever r k 0 := by
  obtain ⟨v,hp,hv,hg,_,he,hl⟩ := Witness.input h
  refine ⟨hp,⟨v,hv,hg⟩,holds ⟨w.length,v,hp,hg,_,he,?_⟩ hp⟩
  rw [Nat.le_antisymm he.size hl]

theorem maximum : Pair k P P ↔ Best k P P := by
  constructor
  · intro hp
    obtain ⟨z,Q,hq⟩ := exists_best k
    refine ⟨(hq.iff_rate P P).mpr ?_, Or.inr ⟨hp.positive,hp⟩⟩
    rw [Nat.mul_comm z P]
    exact Nat.mul_le_mul_left P (Growth.fits hq)
  · intro h
    rcases h.2 with ⟨a,b,_⟩|⟨_,he⟩
    · omega
    · exact he

theorem word :
    (∃ w, w.length=P ∧ permit k w=true) ↔ Best k P P := by
  rw [← maximum]
  constructor
  · rintro ⟨w,rfl,h⟩
    exact Witness.sound h
  · intro hp
    obtain ⟨w,hw,he⟩ := Witness.complete hp
    exact ⟨w,Trace.word_length hw,by rwa [permit,Trace.word_length hw]⟩

theorem above (k : Nat) :
    (∃ w, permit k w=true) ↔ Threshold.Full k := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨_,word.mp ⟨w,rfl,hw⟩⟩
  · rintro ⟨_,h⟩
    obtain ⟨w,_,hw⟩ := word.mpr h
    exact ⟨w,hw⟩

end LangtonsAnt.Bilateral.Active.FullTest

/-!
# Mutual exclusion at arbitrary horizons and completeness
-/
namespace LangtonsAnt.Bilateral.Active.FullTest
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Uniform Optimum Plateau Sentry

variable {s : State} {k K h b i j n m z P : Nat} {w : List Bool}

theorem disjoint (hp : permit k w=true) (hb : blocked k n=true) : False :=
  (below k).mp ⟨n,hb⟩ ((above k).mp ⟨w,hp⟩)

theorem split (k : Nat) :
    ((∃ w, permit k w=true) ∧ ∀ n, blocked k n=false) ∨
    ((∃ n, blocked k n=true) ∧ ∀ w, permit k w=false) := by
  by_cases hh : Threshold.Full k
  · obtain ⟨w,hw⟩ := (above k).mpr hh
    exact Or.inl ⟨⟨w,hw⟩,fun _ => Bool.eq_false_iff.mpr fun hb => disjoint hw hb⟩
  · obtain ⟨n,hn⟩ := (below k).mpr hh
    exact Or.inr ⟨⟨n,hn⟩,fun _ => Bool.eq_false_iff.mpr fun hp => disjoint hp hn⟩

end LangtonsAnt.Bilateral.Active.FullTest
