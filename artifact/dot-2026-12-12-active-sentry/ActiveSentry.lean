import ActiveDeadline
import ActivePlateau

/-!
# The active deadline is intrinsic to the entire read tape

If every active mark has appeared in the first S queries, the
visible count is already the full active cost. Conversely a source
paying only the visible count has no outstanding active marks.
-/
namespace LangtonsAnt.Bilateral.Active.Sentry
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Plateau

variable {s r u : State} {v : Point} {rs : List State}
  {a b i j k n t B H K L M N P Q S W : Nat}

theorem complete_iff (s : State) (S : Nat) :
    Soon s S ↔ Cap s (dots s S).length :=
  ⟨fun hs => FitsCap.complete (s:=s) (M:=S) (Nat.le_refl _) hs,
    tight_soon (s:=s) (r:=s) (Prefix.of_eq rfl S)⟩

theorem transport (h : Soon s S) (he : readColor s=readColor r) : Soon r S := by
  apply (complete_iff _ _).mpr
  rw [← (Prefix.of_eq he S).count]
  exact cap_tape he ((complete_iff _ _).mp h)

theorem shift_tape (he : readColor s=readColor r) (j : Nat) :
    readColor (run s j)=readColor (run r j) := by
  funext i
  rw [read_after,read_after,he]

def OnTime (s : State) (S : Nat) := ∀ i, Soon (run s i) S

theorem OnTime.give (h : OnTime s S) (he : readColor s=readColor r) : OnTime r S :=
  fun i => transport (h i) (shift_tape he i)

theorem OnTime.extend (h : OnTime s S) (hl : S≤M) : OnTime s M :=
  fun i => Window.extend (h i) hl

end LangtonsAnt.Bilateral.Active.Sentry

/-!
# A common deadline for the entire finite menu, at every lag

First take a maximum over one cycle of a single source, then use
translation to propagate indefinitely. The finite menu supplies
one common deadline without any uniform premise on its elements.
-/
namespace LangtonsAnt.Bilateral.Active.Sentry
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Plateau

variable {s r u : State} {v : Point} {rs : List State}
  {a b i j k n t B H K L M N P Q S W : Nat}

theorem cycle (h : HighwayFrom s 0 P v) (hp : 0<P) (hs : Supply s) :
    ∃ S, OnTime s S := by
  obtain ⟨S,ht⟩ := tracks hs P
  refine ⟨S,?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hl : i<P
    · exact ht i hl
    have hu := (ih (i-P) (by omega)).next (suffix h (Nat.zero_le _))
    rwa [← run_add,Nat.sub_add_cancel (Nat.le_of_not_gt hl)] at hu

theorem bound (h : Ready K N r) : ∃ S, OnTime r S := by
  obtain ⟨P,v,hp,_,_,hg⟩ := h.2.1
  exact cycle hg hp h.1.cap.supply

theorem roster (rs : List State) (h : ∀ r ∈ rs, Ready K N r) :
    ∃ S, ∀ r ∈ rs, OnTime r S := by
  induction rs with
  | nil => exact ⟨0,by simp⟩
  | cons r rs ih =>
    obtain ⟨S,hs⟩ := bound (h r List.mem_cons_self)
    obtain ⟨M,hm⟩ := ih (fun u hu => h _ (List.mem_cons_of_mem _ hu))
    refine ⟨S+M,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact hs.extend (by omega)
    · exact (hm u hu).extend (by omega)

theorem deadlines (h : Menu K N L H rs) :
    ∃ S, ∀ s, Forever s K 0 → ∀ j, L≤j → Soon (run s j) S := by
  obtain ⟨S,hs⟩ := roster rs h.2.2.1
  refine ⟨S,?_⟩
  intro s he j hj
  have hb := (h.2.2.2 s 0).1.mpr he
  obtain ⟨r,hr,ht,_⟩ := ((h.2.2.2 s 0).2 hb).2
  have hu := (hs r hr).give ht.symm (j-L)
  rwa [Nat.zero_add,← run_add,Nat.add_sub_of_le hj] at hu

end LangtonsAnt.Bilateral.Active.Sentry

/-!
# Fully charged lags occur with bounded gaps

At the first saturated cap K, the lower cap K−1 cannot support
arbitrarily long all-low intervals. Combine this with the uniform
active deadline on the translating tail.
-/
namespace LangtonsAnt.Bilateral.Active.Sentry
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Plateau

variable {s r u : State} {v : Point} {rs : List State}
  {a b i j k n t B H K L M N P Q S W : Nat}

def Charged (s : State) (K S : Nat) :=
  Soon s S ∧ (dots s S).length=K

def FrequentCharge (s : State) (K L W S : Nat) :=
  ∀ a, L≤a → ∃ j, a≤j ∧ j<a+W ∧ Charged (run s j) K S

theorem positive (h : Threshold.First K) : 0<K := by
  obtain ⟨J,hj,hp,_⟩ := Threshold.minimum
  have := Threshold.ordered hj h
  omega

theorem boxes (f : Threshold.First K) :
    ∃ W, 0<W ∧ ∀ s a, ∃ j, a≤j ∧ j<a+W ∧ ¬low s (K-1) j := by
  have hk := positive f
  obtain ⟨m,hm⟩ := below f (by omega : K-1<K)
  refine ⟨m+1,Nat.succ_pos _,?_⟩
  intro s a
  apply Classical.byContradiction
  intro hn
  apply Nat.not_succ_le_self m
  apply hm s a _
  intro j hj hl
  exact Classical.byContradiction (fun hh => hn ⟨j,hj,hl,hh⟩)

theorem charged (hs : Soon s S) (hc : Cap s K) (hn : ¬Cap s (K-1)) :
    Charged s K S := by
  have hm := of_cap hc S
  have hp := (complete_iff _ _).mp hs
  have h₀ : ¬(dots s S).length≤K-1 := fun hh => hn (enlarge_cap hp hh)
  unfold FitsCap at hm
  exact ⟨hs,by omega⟩

theorem frequent (f : Threshold.First K) (h : Menu K N L H rs) :
    ∃ W S, 0<W ∧ ∀ s, Forever s K 0 → FrequentCharge s K L W S := by
  obtain ⟨W,hw,hb⟩ := boxes f
  obtain ⟨S,hs⟩ := deadlines h
  refine ⟨W,S,hw,?_⟩
  intro s he a ha
  obtain ⟨j,hj,hl,hn⟩ := hb s a
  exact ⟨j,hj,hl,charged (hs s he j (by omega)) (he j (Nat.zero_le _)) hn⟩

end LangtonsAnt.Bilateral.Active.Sentry

/-!
# A charged window forces the competitor right up to its tested endpoint

The comparison source r has already spent all K by lag S.
A competing source s need only pass the visible test through Q.
Crop it there. The equality case in ActiveVisible applies to
this crop, forcing all Q reads, not the actual infinite future.
-/
namespace LangtonsAnt.Bilateral.Active.Sentry
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Plateau

variable {s r u : State} {v : Point} {rs : List State}
  {a b i j k n t B H K L M N P Q S W : Nat}

theorem force (h : Charged r K S) (he : Prefix s r S) (hv : FitsCap s K Q)
    (hs : S≤Q) : Prefix s r Q := by
  have hc := crop_cap hv
  rw [← h.2] at hc
  have hx := tight_tape (he.symm.trans ((replay s Q).cut hs)) hc
  have hy := tight_tape (Prefix.of_eq (s:=r) rfl S) ((complete_iff _ _).mp h.1)
  exact (replay s Q).trans (Prefix.of_eq (hx.trans hy.symm) Q)

def Tests (s : State) (K M n : Nat) :=
  ∀ j, j<n → FitsCap (run s j) K (min M (n-j))

theorem necessary (h : Forever r K 0) (he : Prefix s r n) (M : Nat) : Tests s K M n := by
  intro j hj
  exact (he.after (by omega : j+min M (n-j)≤n)).visible (h j (Nat.zero_le _))

theorem reach (h : FrequentCharge r K L W S) (hl : L+W+S≤t) :
    ∃ j, j+S≤t ∧ t+1≤j+(W+S) ∧ Charged (run r j) K S := by
  obtain ⟨j,hj,hk,hc⟩ := h (t+1-W-S) (by omega)
  exact ⟨j,by omega,by omega,hc⟩

theorem one (h : FrequentCharge r K L W S) (he : Prefix s r t)
    (hv : Tests s K M n) (hl : L+W+S≤t) (hm : W+S≤M) (ht : t<n) :
    readColor s t=readColor r t := by
  obtain ⟨j,hj,hw,hc⟩ := reach h hl
  have hh := force hc (he.after hj)
    ((hv j (by omega)).cut (by omega : t+1-j≤min M (n-j))) (by omega)
  have hi := hh (t-j) (by omega)
  rwa [read_after,read_after,Nat.add_sub_of_le (by omega : j≤t)] at hi

end LangtonsAnt.Bilateral.Active.Sentry

/-!
# Extend over an arbitrary finite tested word, including its last lag

The starting proof needs agreement only through the fixed lag
L+W+S. Every step t after that uses one charged lag that fits
both the left history and the possibly truncated right horizon.
-/
namespace LangtonsAnt.Bilateral.Active.Sentry
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Plateau

variable {s r u : State} {v : Point} {rs : List State}
  {a b i j k n t B H K L M N P Q S W : Nat}

theorem propagate (h : FrequentCharge r K L W S) (he : Prefix s r B)
    (hv : Tests s K M n) (hl : L+W+S≤B) (hm : W+S≤M) :
    Prefix s r n := by
  have hh (t : Nat) (ht : t≤n) : Prefix s r t := by
    induction t with
    | zero => exact he.cut (Nat.zero_le _)
    | succ t ih =>
      have hx := ih (by omega)
      intro j hj
      by_cases hu : j<t
      · exact hx j hu
      have eq : j=t := by omega
      subst j
      by_cases hb : t<B
      · exact he t hb
      · exact one h hx hv (by omega) hm ht
  exact hh n (Nat.le_refl _)

theorem unique (h : FrequentCharge r K L W S) (he : Prefix s r B)
    (hs : Forever s K 0) (hl : L+W+S≤B) : readColor s=readColor r := by
  funext i
  have hv := necessary (s:=s) hs (Prefix.of_eq rfl (i+1)) B
  exact propagate h he hv hl (by omega) i (Nat.lt_succ_self _)

end LangtonsAnt.Bilateral.Active.Sentry
