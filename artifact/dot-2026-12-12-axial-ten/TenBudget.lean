import TenProof
import TenSpan

/-!
# Upper-side exterior divergence through width ten

No height bound or frequency hypothesis on west or lower re-entries
is needed. We use the integrated open-pocket estimate, not a maximum
per wall point multiplied by the height.
-/

namespace LangtonsAnt.Mouth.Pocket.Ten
open AxialTen.Certified (aligned)
open Local (outside depth beyond)
noncomputable section

variable {X Y : Int} {s : State} {n W M K : Nat} {rows : List Int}

theorem covered (hw : W≤10) (hc : Cover X Y W s n rows)
    (hk : outside X Y W s n≤K) :
    upper Y s n ≤ charge W (20*rows.length+42) K := by
  obtain ⟨B,hb,he⟩ := spread aligned hw hc
  exact enclosed hb he hk

theorem covered_from_below (hw : W≤10) (hc : Cover X Y W s n rows)
    (hy : s.pos.2<Y) (hk : outside X Y W s n≤K) :
    upper Y s n ≤ charge W (20*rows.length+21) K :=
  enclosed (Int.le_refl Y) (fun i hi hl => ⟨hl,height aligned hw hc hy i hi⟩) hk

def budget (W M K : Nat) := charge W (20*(M+K)+42) K

theorem occupation (hw : W≤10) (hi : Ink X Y W s n rows)
    (hm : rows.length≤M) (hk : outside X Y W s n≤K) :
    upper Y s n ≤ budget W M K := by
  have h := covered hw (combined hi) hk
  rw [combined_length] at h
  exact Nat.le_trans h (charge_mono W (by omega) K)

theorem from_below (hw : W≤10) (hi : Ink X Y W s n rows) (hy : s.pos.2<Y)
    (hm : rows.length≤M) (hk : outside X Y W s n≤K) :
    upper Y s n ≤ charge W (20*(M+K)+21) K := by
  have h := covered_from_below hw (combined hi) hy hk
  rw [combined_length] at h
  exact Nat.le_trans h (charge_mono W (by omega) K)

theorem measured_bound (X Y : Int) (hw : W≤10) (s : State) (n : Nat) :
    upper Y s n ≤ budget W (inkRows X Y W s n).length (outside X Y W s n) :=
  occupation hw (measured X Y W s n) (Nat.le_refl _) (Nat.le_refl _)

def cap (M K : Nat) := (1660*M+1693*K+3499)*(80*(M+K)+169)^4

theorem quintic (hw : W≤10) (M K : Nat) : budget W M K ≤ cap M K := by
  unfold budget charge cap
  rw [show 33*K+83*(20*(M+K)+42)+13=1660*M+1693*K+3499 by omega,
    show 4*(20*(M+K)+42)+1=80*(M+K)+169 by omega]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by unfold depth; omega))

theorem uniform (hf : FiniteSupport s.board) :
    ∃ M : Nat, ∀ X Y W n K, W≤10 → outside X Y W s n≤K →
      upper Y s n ≤ cap M K := by
  obtain ⟨l,hl⟩ := initial_cover hf
  refine ⟨l.length,?_⟩
  intro X Y W n K hw hk
  exact Nat.le_trans (occupation hw (hl X Y W n) (Nat.le_refl _) hk) (quintic hw _ _)

/-- Even the level Y may be chosen anew when the threshold is expressed
in terms of how many upper queries there have been. -/
theorem adaptive (hf : FiniteSupport s.board) (K : Nat) :
    ∃ A : Nat, ∀ X Y W n, W≤10 → A≤upper Y s n → K<outside X Y W s n := by
  obtain ⟨M,hM⟩ := uniform hf
  refine ⟨cap M K+1,?_⟩
  intro X Y W n hw ht
  apply Nat.lt_of_not_ge
  intro hk
  have := hM X Y W n K hw hk
  omega

/-- A fixed opening visited infinitely often forces unboundedly many
exterior queries uniformly in the location of the ten columns. -/
theorem divergence (hf : FiniteSupport s.board)
    (h : ∀ T : Nat, ∃ i≥T, Y≤(run s i).pos.2) :
    ∀ K : Nat, ∃ N : Nat, ∀ n≥N, ∀ X : Int, ∀ W≤10, K<outside X Y W s n := by
  intro K
  obtain ⟨A,hA⟩ := adaptive hf K
  obtain ⟨N,hN⟩ := (unbounded (fun p => Y≤p.2) s).mp h A
  refine ⟨N,?_⟩
  intro n hn X W hw
  exact hA X Y W n hw (Nat.le_trans hN (tally_progress _ s hn))

end
end LangtonsAnt.Mouth.Pocket.Ten
