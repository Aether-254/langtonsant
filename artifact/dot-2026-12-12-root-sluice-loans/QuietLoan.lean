import QuietAnchors
import BoardTraceDensity

/-!
# The last white query and the next black return

At snapshot n an initially white point that is now black has
a last white query i<n. Unless that point is permanently black,
its first query from n onward is black and occurs at a positive
multiple of four transitions from i.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Loans
open Scars (Scar Anchor Pale)
open BoardTrace (coord Between)

def Outstanding (s : State) (n i : Nat) :=
  i<n ∧ readColor s i=false ∧
  ∀ k, i<k → k<n → (run s k).pos≠(run s i).pos

def Loan (s : State) (n i j : Nat) :=
  i<n ∧ n<j ∧ readColor s i=false ∧ readColor s j=true ∧
  (run s j).pos=(run s i).pos ∧
  ∀ k, i<k → k<j → (run s k).pos≠(run s i).pos

variable {s : State} {n i j W : Nat} {p : Point}

theorem origin (hw : s.board p=false) (hb : (run s n).board p=true) :
    ∃ i, Outstanding s n i ∧ (run s i).pos=p := by
  induction n with
  | zero => simp [hw] at hb
  | succ n ih =>
    rw [run_succ] at hb
    change flip (run s n).board (run s n).pos p=true at hb
    by_cases he : (run s n).pos=p
    · rw [←he,flip_same] at hb
      exact ⟨n,⟨Nat.lt_succ_self _,Bool.not_eq_true' _ |>.mp hb,
        fun k hk hu => by omega⟩,he⟩
    rw [flip_other _ (Ne.symm he)] at hb
    obtain ⟨i,⟨hi,hc,ht⟩,hp⟩ := ih hb
    refine ⟨i,⟨by omega,hc,?_⟩,hp⟩
    intro k hk hu
    by_cases h : k=n
    · rwa [h,hp]
    exact ht k hk (by omega)

theorem pending (h : Outstanding s n i) : (run s n).board (run s i).pos=true := by
  have he : Exposed s i (n-i-1) := ⟨h.2.1,fun k hk hu => h.2.2 k hk (by omega)⟩
  have := h.1
  have ht := stays he
  rwa [show i+(n-i-1)+1=n by omega] at ht

theorem no_visit (hb : (run s n).board p=true)
    (hn : ∀ k, n≤k → (run s k).pos≠p) : Anchor s p := by
  refine ⟨n,?_⟩
  intro k hk
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [run_add]
  exact (board_unchanged_of_avoids _ _ _ (fun i _ => by
    rw [←run_add]
    exact hn _ (by omega))).trans hb

theorem clears (h : Pale s) (p : Point) : ¬Anchor s p := by
  rintro ⟨T,ht⟩
  obtain ⟨k,hk,he⟩ := h p T
  rw [ht k hk] at he
  contradiction

theorem return_of (h : Outstanding s n i)
    (hn : (run s n).pos≠(run s i).pos)
    (ha : ¬Anchor s (run s i).pos) : ∃ j, Loan s n i j := by
  have he : ∃ j, n≤j ∧ (run s j).pos=(run s i).pos := by
    apply Classical.byContradiction
    intro hf
    exact ha (no_visit (pending h) (fun j hj hp => hf ⟨j,hj,hp⟩))
  obtain ⟨j,⟨hj,hh⟩,hu⟩ := exists_first_nat _ he
  have gt : n<j := by
    by_cases heq : n=j
    · exact False.elim (hn (heq.symm ▸ hh))
    omega
  have hv : ∀ k, i<k → k<j → (run s k).pos≠(run s i).pos := by
    intro k hk ht hp
    by_cases hl : k<n
    · exact h.2.2 k hk hl hp
    exact hu k ht ⟨by omega,hp⟩
  have hi := h.1
  have hc := stays (s:=s) (j:=i) (W:=j-i-1)
    ⟨h.2.1,fun k hk ht => hv k hk (by omega)⟩
  rw [show i+(j-i-1)+1=j by omega] at hc
  exact ⟨j,hi,gt,h.2.1,by rwa [readColor,hh],hh,hv⟩

theorem duration (h : Loan s n i j) : i%4=j%4 := by
  have := Lag.multiples h.2.2.2.2.1.symm (Nat.le_of_lt (Nat.lt_trans h.1 h.2.1))
  have := h.1
  have := h.2.1
  omega

theorem miss (h : Loan s n i j) (hw : W<j-i) : cacheMissBit s W j=true := by
  apply (cacheMissBitC_iff _ _ _).mpr
  refine ⟨h.2.2.2.1,?_⟩
  rintro ⟨k,hk,hu,he⟩
  exact h.2.2.2.2.2 k (by omega) hk (he.trans h.2.2.2.2.1)

theorem evict (h : Loan s n i j) (hW : 0<W) (hw : W<j-i) :
    (run s i).pos∈cacheEviction s W (i+W) :=
  eviction hW ⟨h.2.2.1,fun k hk hu => h.2.2.2.2.2 k hk (by omega)⟩

end LangtonsAnt.BlackCountBound.Sluice.Loans
