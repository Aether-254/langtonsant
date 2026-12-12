import LocalTolls
import LocalPaired13
import LocalPattern

/-!
# The finite no-seed delay exceeds the standard highway's asymptotic cost

No checked roster is used. Costs for an unseeded horizontal crossing
grow as 54 times the displacement, up to an explicit additive constant.
The standard drift instead costs 52 per column. Thus the speed witness
is eventually met on standard tails, and any translating period is at
least 52 times the absolute horizontal displacement.
-/

namespace LangtonsAnt.WhiteBarrier.RecordDelay.Paired
open EastExcursionReplay
open WidthTen (AtSeed ClearBand RectangleGuard)

variable {s : State} {X Y B : Int} {N : Nat}

theorem cut_required (a : Local.Window s X B N) (he : X ≤ (run s N).pos.1)
    (hg : Local.noSeed X true B s N) :
    1 + toll ((run s N).pos.1-X) ≤
      ((eastEntries X s N).length:Int) + toll ((run s N).pos.1-X-1) := by
  apply step_toll
  · exact arrivals he (Local.start (T:=d0) a (by decide +kernel))
  · exact fun _ => arrivals he (short1 a (by omega) hg)
  · exact fun _ => arrivals he (short2 a (by omega) hg)
  · exact fun _ => arrivals he (short3 a (by omega) hg)
  · exact fun _ => arrivals he (short4 a (by omega) hg)
  · exact fun _ => arrivals he (short6 a (by omega) hg)
  · exact fun _ => Local.nine_entries a (by omega)
  · exact fun _ => arrivals he (wait11 a (by omega) hg)
  · exact fun _ => arrivals he (wait12 a (by omega) hg)
  · exact fun _ => arrivals he (wait13 a (by omega) hg)

theorem no_seed_fee (a : Local.Window s X B N) (he : X ≤ (run s N).pos.1)
    (hg : Local.noSeed X true B s N) :
    2*((run s N).pos.1-s.pos.1) + 4*toll ((run s N).pos.1-X) ≤ (N:Int)+1 := by
  refine pay_toll (by have := a.start; omega) he ?_
  intro x hx he'
  exact cut_required (a.shift hx) he' (fun h j hj hfront => hg h j hj (by omega))

theorem fast_seed (a : Local.Window s X B N)
    (hfast : (N:Int)+347 < 54*((run s N).pos.1-X)) :
    ∃ j, j ≤ N ∧ X ≤ (run s j).pos.1 ∧ AtSeed B (run s j) := by
  apply Classical.byContradiction
  intro hn
  have h := no_seed_fee a (by omega) (fun _ j hj hx hs => hn ⟨j,hj,hx,hs⟩)
  have := a.start
  have := toll_linear ((run s N).pos.1-X)
  omega

theorem rectangle_trigger (hw : s.pos.1 < X) (hxy : X ≤ Y)
    (hb : ClearBand s X B (B+11)) (hg : RectangleGuard s X Y B (B+11) N)
    (he : Y ≤ (run s N).pos.1)
    (hfast : (N:Int)+1 < 2*(Y-s.pos.1) + 4*toll (Y-X-11)) :
    ∃ D j, (D = B ∨ D = B+1) ∧ j ≤ N ∧ X+11 ≤ (run s j).pos.1 ∧ AtSeed D (run s j) := by
  obtain ⟨D,t,hD,ht,hy,a⟩ := Local.local_window hw hxy hb hg he
  have hy' : X+11 ≤ Y := by
    by_cases h : X+11 ≤ Y
    · exact h
    · have hz : toll (Y-X-11) = 0 := by unfold toll; rw [ite_eq_left (by omega)]
      have := WidthTen.crossing_displacement s N
      omega
  apply Classical.byContradiction
  intro hn
  have h := no_seed_fee a (by omega)
    (fun _ j hj hx hs => hn ⟨D,j,hD,by omega,hx,hs⟩)
  rw [hy,show Y-(X+11) = Y-X-11 by omega] at h
  omega

theorem rectangle_seed (hw : s.pos.1 < X)
    (hb : ClearBand s X B (B+11)) (hg : RectangleGuard s X Y B (B+11) N)
    (he : Y ≤ (run s N).pos.1)
    (hfast : (N:Int)+939 < 54*(Y-X)) :
    ∃ D j, (D = B ∨ D = B+1) ∧ j ≤ N ∧ X+11 ≤ (run s j).pos.1 ∧ AtSeed D (run s j) := by
  have := toll_linear (Y-X-11)
  exact rectangle_trigger hw (by omega) hb hg he (by omega)

theorem rectangle_standard (hw : s.pos.1 < X)
    (hb : ClearBand s X B (B+11)) (hg : RectangleGuard s X Y B (B+11) N)
    (he : Y ≤ (run s N).pos.1)
    (hfast : (N:Int)+939 < 54*(Y-X)) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  obtain ⟨D,j,_,_,_,hy,hd,hmask⟩ := rectangle_seed hw hb hg he hfast
  obtain ⟨T,h⟩ := WidthTen.canonical_seed (s:=run s j) rfl hy hd hmask
  exact ⟨j+T,WidthTen.standard_of_suffix h⟩

theorem box_pattern (hw : s.pos.1 < X)
    (hb : Local.FreshBox s X Y B) (hg : RectangleGuard s X Y B (B+11) N)
    (he : Y ≤ (run s N).pos.1)
    (hfast : (N:Int)+939 < 54*(Y-X)) :
    ∃ D j, (D = B ∨ D = B+1) ∧ j < N ∧ X+11 ≤ (run s j).pos.1 ∧
      Local.Pattern Y D (run s j) := by
  obtain ⟨hb',t,ht,hg',he',same⟩ := Local.reduce_box hb hg he
  obtain ⟨D,j,hD,hj,hx,hp⟩ := rectangle_seed (s:=Local.clip Y s) hw hb' hg' he' (by omega)
  rw [same j hj] at hx hp
  have hm := Local.pattern_iff.mpr hp
  have hj' : j < t := by
    by_cases hj' : j=t
    · subst j
      rw [same t (by omega)] at he'
      change Y ≤ (run s t).pos.1 at he'
      have := hm.1
      omega
    · omega
  exact ⟨D,j,hD,by omega,hx,hm⟩

#print axioms cut_required
#print axioms no_seed_fee
#print axioms fast_seed
#print axioms rectangle_trigger
#print axioms rectangle_seed
#print axioms rectangle_standard
#print axioms box_pattern

private theorem blocks {P T R : Nat} {v : Point} (h : HighwayFrom s T P v)
    (hr : T ≤ R) (k : Nat) :
    (run s (R+P*k)).pos.1 = (run s R).pos.1 + (k:Int)*v.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,(h _ (by omega)).1]
    change (run s (R+P*k)).pos.1 + v.1 = _
    rw [ih,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

/-- This observable is deliberately weaker than a positive asymptotic
gap: an unbounded lead over one column in 54 steps suffices. -/
def UnboundedLead (s : State) : Prop :=
  ∀ C : Int, ∃ n : Nat, (n:Int)+C < 54*(run s n).pos.1

theorem standard_leads {T : Nat} (h : StandardHighwayFrom s T (2,-2)) :
    UnboundedLead s := by
  intro C
  let k := ((T:Int)+C-54*(run s T).pos.1).toNat+1
  refine ⟨T+104*k,?_⟩
  have he := blocks h.1 (Nat.le_refl T) k
  change (run s (T+104*k)).pos.1 = (run s T).pos.1+(k:Int)*2 at he
  rw [he]
  dsimp only [k] at *
  omega

theorem speed_iff_standard {S : Nat} (hf : FiniteSupport s.board)
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+11) :
    UnboundedLead s ↔ ∃ T, StandardHighwayFrom s T (2,-2) := by
  constructor
  · intro h
    let u := run s S
    obtain ⟨X,hx,hw⟩ := DiagonalStrip.fresh_east_cut (finiteSupport_run s hf S)
    obtain ⟨n,hn⟩ := h (max (939+54*X) (54*s.pos.1+27*((S:Int)+1)))
    have hm : S ≤ n := by
      have := WidthTen.crossing_displacement s n
      omega
    have hp : run u (n-S) = run s n := by
      dsimp only [u]
      rw [←run_add,Nat.add_sub_of_le hm]
    have hb : ClearBand u X B (B+11) := fun p hX _ _ => hw p hX
    have hg : RectangleGuard u X (run s n).pos.1 B (B+11) (n-S) := by
      intro i _ _ _
      dsimp only [u]
      rw [←run_add]
      exact hs _ (by omega)
    obtain ⟨T,hT⟩ := rectangle_standard hx hb hg (by rw [hp]; omega) (by omega)
    exact ⟨S+T,WidthTen.standard_of_suffix hT⟩
  · rintro ⟨T,h⟩
    exact standard_leads h

theorem rapid_translation {T P : Nat} {v : Point} (h : HighwayFrom s T P v)
    (hfast : (P:Int) < 54*v.1) : UnboundedLead s := by
  intro C
  let k := ((T:Int)+C-54*(run s T).pos.1).toNat+1
  have hn := Int.mul_le_mul_of_nonneg_left
    (show (P:Int)+1 ≤ 54*v.1 by omega) (show (0:Int) ≤ (k:Int) by omega)
  rw [Int.mul_add,Int.mul_one,Int.mul_comm (k:Int) (P:Int),
    ←Int.mul_assoc,Int.mul_comm (k:Int) 54,Int.mul_assoc] at hn
  refine ⟨T+P*k,?_⟩
  rw [blocks h (Nat.le_refl T) k, Int.natCast_add,Int.natCast_mul]
  dsimp only [k] at *
  omega

theorem periodic_gap_east {P T S : Nat} {v : Point} (hf : FiniteSupport s.board)
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+11)
    (h : HighwayFrom s T P v) : 52*v.1 = P ∨ 54*v.1 ≤ P := by
  by_cases hfast : (P:Int) < 54*v.1
  · obtain ⟨t,ht⟩ := (speed_iff_standard hf hs).mp (rapid_translation h hfast)
    have h1 := blocks (R:=T+t) h (by omega) 104
    have h2 := blocks (R:=T+t) ht.1 (by omega) P
    rw [Nat.mul_comm 104 P] at h2
    change (run s (T+t+P*104)).pos.1 = (run s (T+t)).pos.1+(P:Int)*2 at h2
    omega
  · omega

theorem periodic_gap {P T S : Nat} {v : Point} (hf : FiniteSupport s.board)
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+11)
    (h : HighwayFrom s T P v) : 52*v.1.natAbs = P ∨ 54*v.1.natAbs ≤ P := by
  have hpos := periodic_gap_east hf hs h
  have hrot (n : Nat) (hn : S ≤ n) :
      -B-11 ≤ weight (run (rotateState .south s) n).pos ∧
      weight (run (rotateState .south s) n).pos ≤ -B-11+11 := by
    rw [rotate_run]
    obtain ⟨hlo,hhi⟩ := hs n hn
    change -B-11 ≤ -(run s n).pos.1 + -(run s n).pos.2 ∧
      -(run s n).pos.1 + -(run s n).pos.2 ≤ -B-11+11
    unfold weight at hlo hhi
    omega
  have hneg := periodic_gap_east (finiteSupport_rotate hf .south) hrot (h.rotate .south)
  change 52*(-v.1) = (P:Int) ∨ 54*(-v.1) ≤ (P:Int) at hneg
  omega

theorem periodic_rate {P T S : Nat} {v : Point} (hf : FiniteSupport s.board)
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+11)
    (h : HighwayFrom s T P v) : 52*v.1.natAbs ≤ P := by
  have := periodic_gap hf hs h
  omega

#print axioms standard_leads
#print axioms speed_iff_standard
#print axioms periodic_gap
#print axioms periodic_rate

end LangtonsAnt.WhiteBarrier.RecordDelay.Paired
