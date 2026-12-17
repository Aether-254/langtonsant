import ActiveSentry

/-!
# One table of existential cutoffs at the first saturated cap

B controls the initial agreement. M is the largest amount of
lookahead used by a test, and can be chosen independently of the
whole word length n once n is at least M.
-/
namespace LangtonsAnt.Bilateral.Active.Sight
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Plateau Sentry

variable {s r u : State} {v : Point} {rs : List State}
  {a b i j k n t B H K L M N P Q S W : Nat}

structure Rule (K N L H W S B M : Nat) (rs : List State) : Prop where
  menu : Menu K N L H rs
  charge : ∀ s, Forever s K 0 → FrequentCharge s K L W S
  positive : 0<W
  room : L+W+S≤B
  span : H≤B
  common : Common B M

theorem setup (f : Threshold.First K) : ∃ N L H W S B M rs, Rule K N L H W S B M rs := by
  obtain ⟨N,L,H,rs,h⟩ := Plateau.uniform f
  obtain ⟨W,S,hw,hc⟩ := Sentry.frequent f h
  obtain ⟨M,hm⟩ := Deadline.common (L+W+S+H)
  exact ⟨N,L,H,W,S,L+W+S+H,M,rs,h,hc,hw,by omega,by omega,hm⟩

theorem window (h : Rule K N L H W S B M rs) : W+S≤M := by
  have hr := h.room
  have hm := h.common.1
  omega

theorem enough (h : Rule K N L H W S B M rs) : 0<M := by
  have hw := h.positive
  have := window h
  omega

end LangtonsAnt.Bilateral.Active.Sight

/-!
# The first B steps select a single finite extending candidate

The visible tests at the left edge have at least the lookahead
M−j required by Deadline, including when n=M.
-/
namespace LangtonsAnt.Bilateral.Active.Sight
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Plateau Sentry

variable {s r u : State} {v : Point} {rs : List State}
  {a b i j k n t B H K L M N P Q S W : Nat}

theorem block_from (h : Common B M) (hn : M≤n) (he : Tests s k M n)
    (ht : Profile s B M t) : Block (crop s t) k 0 B := by
  have hb := h.1
  intro j _ hj
  apply ht.2.2.2 j (by omega)
  exact (he j (by omega)).cut (by omega)

theorem anchor (h : Rule K N L H W S B M rs) (hn : M≤n) (he : Tests s K M n) :
    ∃ t, Profile s B M t ∧ Forever (crop s t) K 0 ∧ Trigger.At (crop s t) N L := by
  obtain ⟨t,ht⟩ := h.common.2 s
  have hb := block_from h.common hn he ht
  have hh : Block (crop s t) K 0 H := by
    have := h.span
    exact fun j hj hl => hb j hj (by omega)
  have hr := h.menu.2.2.2 (crop s t) 0
  have ha := (hr.2 hh).1
  rw [Nat.zero_add] at ha
  exact ⟨t,ht,hr.1.mp hh,ha⟩

def Extends (s r : State) (K n : Nat) := Prefix s r n ∧ Forever r K 0

theorem single (h : Rule K N L H W S B M rs) (hb : B≤n)
    (hr : Extends s r K n) (hu : Extends s u K n) : readColor r=readColor u :=
  Sentry.unique (h.charge _ hu.2) ((hr.1.symm.trans hu.1).cut hb) hr.2 h.room

end LangtonsAnt.Bilateral.Active.Sight

/-!
# Exact finite-word recognition, including uniqueness of the extension

The agreement in the conclusion reaches the last query of the
input word. The crop time can be earlier than that query.
-/
namespace LangtonsAnt.Bilateral.Active.Sight
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Plateau Sentry

variable {s r u : State} {v : Point} {rs : List State}
  {a b i j k n t B H K L M N P Q S W : Nat}

def Witness (s : State) (K N L B M n t : Nat) :=
  Profile s B M t ∧ Extends s (crop s t) K n ∧
  Trigger.At (crop s t) N L ∧ FiniteSupport (crop s t).board ∧
  ∀ r, Extends s r K n → readColor r=readColor (crop s t)

theorem checked_iff (h : Rule K N L H W S B M rs) (hn : M≤n) :
    Tests s K M n ↔ ∃ t, Witness s K N L B M n t := by
  constructor
  · intro he
    obtain ⟨t,ht,hf,ha⟩ := anchor h hn he
    have hp := propagate (h.charge _ hf) ht.prefix_eq he h.room (window h)
    have hx : Extends s (crop s t) K n := ⟨hp,hf⟩
    exact ⟨t,ht,hx,ha,crop_finite _ _,fun _ hr => single h (Nat.le_trans h.common.1 hn) hr hx⟩
  · rintro ⟨_,_,⟨hp,hf⟩,_⟩
    exact necessary hf hp M

theorem extension_iff (h : Rule K N L H W S B M rs) (hn : M≤n) :
    Tests s K M n ↔ ∃ r, Extends s r K n := by
  constructor
  · intro he
    obtain ⟨t,ht⟩ := (checked_iff h hn).mp he
    exact ⟨_,ht.2.1⟩
  · rintro ⟨_,hp,hf⟩
    exact necessary hf hp M

theorem unique_future (h : Rule K N L H W S B M rs) (hn : M≤n) (he : Tests s K M n) :
    ∃ r, FiniteSupport r.board ∧ Extends s r K n ∧ Trigger.At r N L ∧
      ∀ u, Extends s u K B → readColor u=readColor r := by
  obtain ⟨t,_,hx,ha,hf,_⟩ := (checked_iff h hn).mp he
  exact ⟨crop s t,hf,hx,ha,fun _ hu => single h (Nat.le_refl B) hu
    ⟨hx.1.cut (Nat.le_trans h.common.1 hn),hx.2⟩⟩

end LangtonsAnt.Bilateral.Active.Sight

/-!
# An everywhere rolling cap, unlike one observation, identifies the actual tail

Use the same anchor once for all subsequent finite words. Equality
of the full read tapes transfers the real future-active caps back.
-/
namespace LangtonsAnt.Bilateral.Active.Sight
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Plateau Sentry

variable {s r u : State} {v : Point} {rs : List State}
  {a b i j k n t B H K L M N P Q S W : Nat}

def Rolling (s : State) (K M b : Nat) := ∀ j, b≤j → Observed s K M j

theorem tested (h : Rolling s K M 0) (n : Nat) : Tests s K M n :=
  fun j _ => FitsCap.cut (h j (Nat.zero_le _)) (Nat.min_le_left _ _)

theorem whole (h : Rule K N L H W S B M rs) (hr : Rolling s K M 0) :
    Forever s K 0 := by
  obtain ⟨t,ht,hf,_⟩ := anchor h (Nat.le_refl _) (tested hr M)
  have he : readColor s=readColor (crop s t) := by
    funext i
    exact propagate (h.charge _ hf) ht.prefix_eq (tested hr (i+1)) h.room
      (window h) i (Nat.lt_succ_self i)
  intro i hi
  exact cap_tape (shift_tape he.symm i) (hf i hi)

theorem rolling_iff (h : Rule K N L H W S B M rs) :
    Rolling s K M b ↔ Forever s K b := by
  constructor
  · intro hr
    have hu : Rolling (run s b) K M 0 := by
      intro j _
      unfold Observed
      rw [← run_add]
      exact hr (b+j) (Nat.le_add_right _ _)
    intro j hj
    have hc := whole h hu (j-b) (Nat.zero_le _)
    unfold low at hc
    rwa [← run_add,Nat.add_sub_of_le hj] at hc
  · exact fun hf i hi => of_cap (hf i hi) _

theorem onset (h : Rule K N L H W S B M rs) (hr : Rolling s K M b) :
    Trigger.At s N (b+L) ∧ ∃ r ∈ rs, readColor (run s (b+L))=readColor r ∧
      Path (north (run s (b+L))) r := by
  have hb := h.menu.2.2.2 s b
  exact hb.2 (hb.1.mpr ((rolling_iff h).mp hr))

end LangtonsAnt.Bilateral.Active.Sight

/-!
# The finite test uses only the word, not unseen board metadata

Use every truncated horizon exactly once, including for the last
lag, where there is just one read to inspect when M is positive.
-/
namespace LangtonsAnt.Bilateral.Active.Sight
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Plateau Sentry

variable {s r u : State} {v : Point} {rs : List State}
  {a b i j k n t B H K L M N P Q S W : Nat}

def test (s : State) (k M n : Nat) :=
  (List.range n).all (fun j => watch (run s j) k (min M (n-j)))

theorem test_iff : test s k M n=true ↔ Tests s k M n := by
  unfold test Tests
  simp only [List.all_eq_true,List.mem_range,watch_iff]

theorem same_test (h : Prefix s r n) (k M : Nat) : test s k M n=test r k M n := by
  apply Bool.eq_iff_iff.mpr
  rw [test_iff,test_iff]
  constructor
  · exact fun ht j hj => ((h.after (by omega : j+min M (n-j)≤n)).fits k).mp (ht _ hj)
  · exact fun ht j hj => ((h.after (by omega : j+min M (n-j)≤n)).fits k).mpr (ht _ hj)

theorem recognize (f : Threshold.First K) :
    ∃ M N L, 0<M ∧ ∀ s n, M≤n →
      (test s K M n=true ↔ ∃ r, Extends s r K n) ∧
      (test s K M n=true → ∃ r, FiniteSupport r.board ∧ Extends s r K n ∧
        Trigger.At r N L ∧ ∀ u, Extends s u K n → readColor u=readColor r) ∧
      (∀ b, Rolling s K M b ↔ Forever s K b) := by
  obtain ⟨N,L,_,_,_,_,M,_,h⟩ := setup f
  refine ⟨M,N,L,enough h,?_⟩
  intro s n hn
  refine ⟨test_iff.trans (extension_iff h hn),?_,fun _ => rolling_iff h⟩
  intro he
  obtain ⟨t,_,hx,ha,hf,hu⟩ := (checked_iff h hn).mp (test_iff.mp he)
  exact ⟨crop s t,hf,hx,ha,hu⟩

end LangtonsAnt.Bilateral.Active.Sight

/-!
# Below the threshold even long visible-only blocks are impossible

Choose one finite word length for the smaller cap, uniformly
before the input. At and above the threshold one finite example
passes all word lengths and all lookaheads.
-/
namespace LangtonsAnt.Bilateral.Active.Sight
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Plateau Sentry

variable {s r u : State} {v : Point} {rs : List State}
  {a b i j k n t B H K L M N P Q S W : Nat}

theorem none_below (f : Threshold.First K) (hk : k<K) :
    ∃ M, 0<M ∧ ∀ s n, M≤n → ¬Tests s k M n := by
  obtain ⟨m,hm⟩ := Plateau.below f hk
  obtain ⟨M,h⟩ := Deadline.common (m+1)
  refine ⟨M,Nat.lt_of_lt_of_le (Nat.succ_pos _) h.1,?_⟩
  intro s n hn he
  obtain ⟨t,ht⟩ := h.2 s
  exact Nat.not_succ_le_self _ (hm _ _ _ (block_from h hn he ht))

theorem visible_threshold (f : Threshold.First K) (k : Nat) :
    (∀ M n, ∃ s, Tests s k M n) ↔ K≤k := by
  constructor
  · intro ha
    apply Nat.le_of_not_gt
    intro hk
    obtain ⟨M,_,hh⟩ := none_below f hk
    obtain ⟨s,hs⟩ := ha M M
    exact hh s M (Nat.le_refl _) hs
  · intro hk M n
    obtain ⟨s,_,_,hf⟩ := first_model f
    have hr : Forever s k 0 := fun j hj => enlarge_cap (hf j hj) hk
    exact ⟨s,necessary hr (Prefix.of_eq rfl n) M⟩

end LangtonsAnt.Bilateral.Active.Sight
