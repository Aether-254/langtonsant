import Period104Bridge
import AxialAll
import DiagonalColumnPeriodBound

namespace LangtonsAnt

/-- Intermediate target needed to exclude the sole remaining short
oblique direction. A 38-step global coordinate clock implies it. -/
def ExcludeOblique102 : Prop :=
  ∀ {s : State} {T : Nat} {v : Point},
    FiniteSupport s.board → ThreeOneDrift v → HighwayFrom s T 102 v → False

theorem excludeOblique102_of_clock38
    (clock : ∀ {s : State} {T P : Nat} {v : Point}, FiniteSupport s.board →
      HighwayFrom s T P v → 38*max v.1.natAbs v.2.natAbs≤P) :
    ExcludeOblique102 := by
  intro s T v hf hv h
  have ht := clock hf h
  unfold ThreeOneDrift at hv
  omega

theorem HighwayFrom.no_short_period_of_shape {s : State} {T P : Nat} {v : Point}
    (diag : ∀ {Q : Nat}, Q<104 → DiagonalSpanBound Q)
    (oblique : ExcludeOblique102) (hf : FiniteSupport s.board) (hp : 0<P)
    (h : HighwayFrom s T P v) : 104≤P := by
  apply Nat.le_of_not_gt
  intro hlt
  rcases h.short_diagonal_or_oblique102 hf hp (by omega) with hd | ⟨ho,h102⟩
  · have h68 := h.sixty_eight_le_period hf hp
    have hp104 := short_diagonal_period_of_span (diag hlt) hf (by omega) (by omega) hd h
    omega
  · subst P
    exact oblique hf ho h

theorem ConsistentWord.no_short_period_of_shape {P : Nat} {w : Nat → Bool}
    (diag : ∀ {Q : Nat}, Q<104 → DiagonalSpanBound Q)
    (oblique : ExcludeOblique102) (h : ConsistentWord P w) : 104≤P :=
  (h.realization_highway h.period_pos).no_short_period_of_shape diag oblique
    (wordRealization_finite P w) h.period_pos


open EastExcursionReplay DiagonalStrip

/-- A local substitute for the full 38-clock: some positive weighted
combination of three far cuts consumes at least forty entries. -/
def TenthTransfer (K : Nat) (a b : Int) : Prop :=
  ∀ {s : State} {X : Int} {N : Nat}, s.pos.1<X →
    (∀ p : Point, X≤p.1 → s.board p=false) →
    X+K≤(run s N).pos.1 →
    10≤(eastEntries X s N).length ∨
      40≤2*(eastEntries X s N).length + (eastEntries (X+a) s N).length +
        (eastEntries (X+b) s N).length

theorem excludeOblique102_of_transfer {K : Nat} {a b : Int}
    (hlocal : TenthTransfer K a b) (ha : 0≤a) (hb : 0≤b) :
    ExcludeOblique102 := by
  intro s T v hf hv h
  obtain ⟨_,r,d,_,hrot,A,hA⟩ := h.short_oblique_exact_nine hf (by decide) (by decide) hv
  let t := run (rotateState r s) T
  change ∀ X≥A, (∀ N, (eastEntries X t N).length≤9) ∧
    (∀ N, X+13≤(run t N).pos.1 → (eastEntries X t N).length=9) at hA
  have ht := h.rotate r
  rw [hrot] at ht
  have hp (n : Nat) (_ : 0≤n) :
      (run t (n+102)).pos.1=(run t n).pos.1+3 := by
    simpa only [t,←run_add,Nat.add_assoc] using
      congrArg Prod.fst (ht (T+n) (by omega)).1
  obtain ⟨C,hC,hwhite⟩ := fresh_east_cut (finiteSupport_run _ (finiteSupport_rotate hf r) T)
  change t.pos.1<C at hC
  let X := max A C
  let k := (X+K-t.pos.1).toNat+1
  have hh : (run t (102*k)).pos.1=t.pos.1+(k:Int)*3 := by
    simpa only [Nat.zero_add,Nat.add_zero,run_zero] using x_period_blocks hp k 0
  have hn : X+K≤(run t (102*k)).pos.1 := by
    rw [hh]
    dsimp [k]
    omega
  have hXC : C≤X := Int.le_max_right A C
  have hXA : A≤X := Int.le_max_left A C
  rcases hlocal (s:=t) (X:=X) (N:=102*k) (by omega) (fun p hpx => hwhite p (by omega)) hn with h10 | h40
  · have h9 := (hA X hXA).1 (102*k)
    omega
  · have h9 := (hA X hXA).1 (102*k)
    have h9a := (hA (X+a) (by omega)).1 (102*k)
    have h9b := (hA (X+b) (by omega)).1 (102*k)
    omega

#print axioms excludeOblique102_of_transfer

#print axioms excludeOblique102_of_clock38
#print axioms HighwayFrom.no_short_period_of_shape
#print axioms ConsistentWord.no_short_period_of_shape

end LangtonsAnt
