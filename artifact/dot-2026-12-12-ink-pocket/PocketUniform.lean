import PocketBudget
import MouthInfinite

/-!
# Uniform escape from nine columns on the upper side

For finite support the number of exterior queries must diverge
uniformly in the choice of the columns whenever the number of upper
queries diverges. No restrictions are placed on the lower side.
-/

namespace LangtonsAnt.Mouth.Pocket
open Local (outside depth beyond)
noncomputable section

variable {X Y : Int} {s : State} {n W M K : Nat} {rows : List Int}

/-- Distinct initially black queried rows inside the upper half-strip,
without the initial row. -/
def inkRows (X Y : Int) (W : Nat) (s : State) (n : Nat) : List Int :=
  (((List.range n).filter fun i => decide (Y≤(run s i).pos.2 ∧
    (run s i).pos.2≠s.pos.2 ∧ X≤(run s i).pos.1 ∧ (run s i).pos.1<X+W ∧
    s.board (run s i).pos=true)).map fun i => (run s i).pos.2).eraseDups

theorem measured (X Y : Int) (W : Nat) (s : State) (n : Nat) :
    Ink X Y W s n (inkRows X Y W s n) := by
  intro i ht hy hr hl hu hb
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨i,
    List.mem_filter.mpr ⟨List.mem_range.mpr ht,decide_eq_true ⟨hy,hr,hl,hu,hb⟩⟩,rfl⟩)

theorem measured_bound (X Y : Int) (hw : W≤9) (s : State) (n : Nat) :
    upper Y s n ≤ budget W (inkRows X Y W s n).length (outside X Y W s n) :=
  occupation hw (measured X Y W s n) (Nat.le_refl _) (Nat.le_refl _)

/-- An explicit quartic majorant, common to all widths through nine. -/
def cap (M K : Nat) := (996*M+1029*K+2088)*(48*(M+K)+101)^3

theorem quartic (hw : W≤9) (M K : Nat) : budget W M K ≤ cap M K := by
  unfold budget charge cap
  rw [show 33*K+83*(12*(M+K)+25)+13=996*M+1029*K+2088 by omega,
    show 4*(12*(M+K)+25)+1=48*(M+K)+101 by omega]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by unfold depth; omega))

theorem initial_cover (hf : FiniteSupport s.board) :
    ∃ rows : List Int, ∀ X Y W n, Ink X Y W s n rows := by
  obtain ⟨cells,hc⟩ := hf
  refine ⟨cells.map Prod.snd,?_⟩
  intro X Y W n i _ _ _ _ _ hb
  exact List.mem_map.mpr ⟨_,hc _ hb,rfl⟩

theorem uniform (hf : FiniteSupport s.board) :
    ∃ M : Nat, ∀ X Y W n K, W≤9 → outside X Y W s n≤K →
      upper Y s n ≤ cap M K := by
  obtain ⟨l,hl⟩ := initial_cover hf
  refine ⟨l.length,?_⟩
  intro X Y W n K hw hk
  exact Nat.le_trans (occupation hw (hl X Y W n) (Nat.le_refl _) hk) (quartic hw _ _)

/-- Even the best placement of the nine columns, chosen separately
for each prefix, cannot keep the exterior count below a fixed K. -/
theorem divergence (hf : FiniteSupport s.board)
    (h : ∀ T : Nat, ∃ i≥T, Y≤(run s i).pos.2) :
    ∀ K : Nat, ∃ N : Nat, ∀ n≥N, ∀ X : Int, ∀ W≤9, K<outside X Y W s n := by
  obtain ⟨M,hM⟩ := uniform hf
  intro K
  obtain ⟨N,hN⟩ := (unbounded (fun p => Y≤p.2) s).mp h (cap M K+1)
  refine ⟨N,?_⟩
  intro n hn X W hw
  apply Nat.lt_of_not_ge
  intro hk
  have := hM X Y W n K hw hk
  have := tally_progress (fun p => Y≤p.2) s hn
  unfold upper at *
  omega

private theorem all_upper (s : State) (n : Nat) (hy : Y≤s.pos.2-n) :
    upper Y s n=n := by
  unfold upper
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have := StripFour.move_y s
    rw [tally_step,ite_eq_left (by omega),ih (step s) (by omega)]

/-- Any n-move window; all queries are counted. The n-th endpoint
can be anywhere. -/
theorem whole (hw : W≤9)
    (hi : ∀ i, i<n → (run s i).pos.2≠s.pos.2 → X≤(run s i).pos.1 →
      (run s i).pos.1<X+W → s.board (run s i).pos=true → (run s i).pos.2∈rows)
    (hk : tally (beyond X W) s n ≤ K) : n ≤ budget W rows.length K := by
  let Y := s.pos.2-n
  have hc : Ink X Y W s n rows := fun i ht _ => hi i ht
  have he : outside X Y W s n≤K :=
    Nat.le_trans (tally_mono (fun p h => h.2) s n) hk
  have := occupation hw hc (Nat.le_refl _) he
  rwa [all_upper s n (Int.le_refl _)] at this

end
end LangtonsAnt.Mouth.Pocket
