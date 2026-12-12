import TwelveWait9
import LocalRectangle

/-!
# Local delays in the first wider strip

In a fresh span-twelve corridor with aligned axes, a crossing of eight
columns requires nine entries. A crossing of thirteen columns requires
ten entries or produces a projected canonical seed. Charge the entry
counts on all cuts to actual horizontal moves. The two possible offsets
of an aligned standard subband are tested independently of outer bits.
-/

namespace LangtonsAnt.WhiteBarrier.SubDelay.Twelve
open EastExcursionReplay
open RecordDelay (series series_length east_charge hbit)
open WidthTen (ClearBand RectangleGuard BandGuard AtSeed)

variable {s : State} {X Y B : Int} {N : Nat} {early : Bool}

def fee (early : Bool) (d : Int) : Int :=
  if d < 1 then 0
  else if d < 2 then d
  else if d < 3 then 2*d-1
  else if d < 5 then 3*d-3
  else if d < 6 then 4*d-7
  else if d < 7 then 6*d-17
  else if d < 8 then 7*d-23
  else if early = true ∧ 13 ≤ d then 9*d-42
  else 8*d-30

theorem fee_linear (d : Int) : 8*d-30 ≤ fee false d ∧ 9*d-42 ≤ fee true d := by
  constructor <;> simp [fee]
  all_goals repeat' first | omega | split

set_option maxHeartbeats 2000000 in
theorem fee_step {n : Nat} {d : Int} (h1 : 1 ≤ n)
    (h2 : 1 ≤ d → 2 ≤ n)
    (h3 : 2 ≤ d → 3 ≤ n)
    (h4 : 3 ≤ d → 4 ≤ n)
    (h5 : 5 ≤ d → 5 ≤ n)
    (h7 : 6 ≤ d → 7 ≤ n)
    (h8 : 7 ≤ d → 8 ≤ n)
    (h9 : 8 ≤ d → 9 ≤ n)
    (h10 : early = true → 13 ≤ d → 10 ≤ n) :
    1 + fee early d ≤ n + fee early (d-1) := by
  cases early with
  | false =>
    simp [fee]
    repeat' first | omega | split
  | true =>
    specialize h10 rfl
    simp [fee]
    repeat' first | omega | split

private theorem one_entry (h0 : s.pos.1 < X) (he : X ≤ (run s N).pos.1) :
    1 ≤ (eastEntries X s N).length := by
  obtain ⟨t,ht,hx,hmin⟩ := least_witness (fun t => East X (run s t)) N he
  have hp : t ≠ 0 := by
    intro h
    rw [h,run_zero] at hx
    change X ≤ s.pos.1 at hx
    omega
  obtain ⟨j,rfl⟩ : ∃ j, t=j+1 := ⟨t-1,by omega⟩
  have hm : j ∈ eastEntries X s N :=
    mem_eastEntries.mpr ⟨by omega,hmin j (by omega),hx⟩
  exact List.length_pos_of_mem hm

theorem pay_toll (toll : Int → Int) (hz : toll (-1) = 0)
    (hw : s.pos.1 < X) (he : X ≤ (run s N).pos.1)
    (hcut : ∀ x, X ≤ x → x ≤ (run s N).pos.1 →
      1 + toll ((run s N).pos.1-x) ≤
        ((eastEntries x s N).length:Int) + toll ((run s N).pos.1-x-1)) :
    2*((run s N).pos.1-s.pos.1) + 4*toll ((run s N).pos.1-X) ≤ (N:Int)+1 := by
  let y := (run s N).pos.1
  let P (x : Int) := toll (y-max X x)
  have per (x : Int) (hx : s.pos.1 < x) (hy : x ≤ y) :
      1 + P x ≤ ((eastEntries x s N).length:Int) + P (x+1) := by
    dsimp only [P]
    by_cases h : X ≤ x
    · rw [Int.max_eq_right h,Int.max_eq_right (by omega : X ≤ x+1),
        show y-(x+1) = y-x-1 by omega]
      exact hcut x h hy
    · rw [Int.max_eq_left (by omega : x ≤ X),Int.max_eq_left (by omega : x+1 ≤ X)]
      have := one_entry (N:=N) hx hy
      omega
  have acc (n : Nat) (hn : s.pos.1+n ≤ y) :
      (n:Int) + P (s.pos.1+1) ≤
        ((series s N (s.pos.1+1) n).length:Int) + P (s.pos.1+1+n) := by
    induction n with
    | zero => simp [series]
    | succ n ih =>
      specialize ih (by omega)
      have hp := per (s.pos.1+1+n) (by omega) (by omega)
      rw [series,List.length_append,
        show s.pos.1+1+((n+1:Nat):Int) = s.pos.1+1+n+1 by omega]
      omega
  let d := (y-s.pos.1).toNat
  have hd : (d:Int) = y-s.pos.1 := by dsimp [d,y]; omega
  have htel := acc d (by omega)
  have hstart : P (s.pos.1+1) = toll (y-X) := by
    dsimp only [P]
    rw [Int.max_eq_left (by omega : s.pos.1+1 ≤ X)]
  have hlast : P (s.pos.1+1+d) = 0 := by
    dsimp only [P]
    have hxy : X ≤ y := he
    rw [Int.max_eq_right (by omega : X ≤ s.pos.1+1+d),
      show y-(s.pos.1+1+d) = -1 by omega]
    exact hz
  rw [hstart,hlast] at htel
  have hs := series_length s N (s.pos.1+1) d
  have hc := east_charge s N
  have hb (u : State) : 0 ≤ hbit u ∧ hbit u ≤ 1 := by
    unfold hbit
    split <;> omega
  have hb0 := hb s
  have hb1 := hb (run s N)
  dsimp only [y] at hd htel
  omega

theorem nine_entries (a : Window 13 s X B N) (hend : X+8 ≤ (run s N).pos.1) :
    9 ≤ (eastEntries X s N).length :=
  arrivals (by omega) (wait8 a hend)

theorem ten_entries (a : Window 13 s X B N) (hend : X+13 ≤ (run s N).pos.1)
    (hg : noSeed 13 X true B s N) : 10 ≤ (eastEntries X s N).length :=
  arrivals (by omega) (wait9 a hend hg)

theorem required (a : Window 13 s X B N) (he : X ≤ (run s N).pos.1)
    (hg : noSeed 13 X early B s N) :
    1 + fee early ((run s N).pos.1-X) ≤
      ((eastEntries X s N).length:Int) + fee early ((run s N).pos.1-X-1) := by
  apply fee_step
  · exact one_entry (by have := a.start; omega) he
  · exact fun _ => arrivals he (wait1 a (by omega))
  · exact fun _ => arrivals he (wait2 a (by omega))
  · exact fun _ => arrivals he (wait3 a (by omega))
  · exact fun _ => arrivals he (wait4 a (by omega))
  · exact fun _ => arrivals he (wait6 a (by omega))
  · exact fun _ => arrivals he (wait7 a (by omega))
  · exact fun _ => nine_entries a (by omega)
  · intro h _
    subst early
    exact ten_entries a (by omega) hg

theorem paid (a : Window 13 s X B N) (he : X ≤ (run s N).pos.1)
    (hg : noSeed 13 X early B s N) :
    2*((run s N).pos.1-s.pos.1) + 4*fee early ((run s N).pos.1-X) ≤ (N:Int)+1 := by
  refine pay_toll (fee early) rfl (by have := a.start; omega) he ?_
  intro x hx he'
  exact required (a.shift hx) he' (fun h j hj hfront => hg h j hj (by omega))

theorem finite_rate (a : Window 13 s X B N) : 34*((run s N).pos.1-X) ≤ (N:Int)+99 := by
  by_cases he : X ≤ (run s N).pos.1
  · have h := paid (early:=false) a he (by intro h; contradiction)
    have := a.start
    have := (fee_linear ((run s N).pos.1-X)).1
    omega
  · omega

theorem fast_seed (a : Window 13 s X B N)
    (hfast : (N:Int)+147 < 38*((run s N).pos.1-X)) :
    ∃ j, j ≤ N ∧ X ≤ (run s j).pos.1 ∧
      (AtSeed B (run s j) ∨ AtSeed (B+2) (run s j)) := by
  apply Classical.byContradiction
  intro hn
  have h := paid (early:=true) a (by omega)
    (fun _ j hj hx hs => hn ⟨j,hj,hx,
      (Subband.aligned_twelve (a.axis.trans (axisParity_run s j).symm)).mp hs⟩)
  have := a.start
  have := (fee_linear ((run s N).pos.1-X)).2
  omega

#print axioms nine_entries
#print axioms ten_entries
#print axioms paid
#print axioms finite_rate
#print axioms fast_seed

/-- A full thirteen-span fresh rectangle loses one vertical rim. The
arrival at its far edge is horizontal, so that rim is absent even there. -/
theorem trim_thirteen (hw : s.pos.1 < X) (hxy : X ≤ Y)
    (hb : ClearBand s X B (B+13)) (hg : RectangleGuard s X Y B (B+13) N)
    (he : Y ≤ (run s N).pos.1) :
    ∃ D t, (D = B ∨ D = B+1) ∧ t ≤ N ∧ (run s t).pos.1 = Y ∧
      Window 13 s (X+11) D t := by
  obtain ⟨M,hM,hy,hd,hg'⟩ := RecordDelay.Local.first_door hw hxy hg he
  have hp : 0 ≤ axisParity s ∧ axisParity s ≤ 1 := by unfold axisParity; omega
  obtain ⟨D,hD,ha⟩ : ∃ D, (D = B ∨ D = B+1) ∧ (D+1)%2 = axisParity s := by
    by_cases h : (B+1)%2 = axisParity s
    · exact ⟨B,Or.inl rfl,h⟩
    · exact ⟨B+1,Or.inr rfl,by omega⟩
  refine ⟨D,M+1,hD,hM,hy,by decide,by omega,?_,ha,?_⟩
  · intro p hx hl hu
    simp [hb p (by omega) (by omega) (by omega)]
  · intro j hj hx
    have hl := hg' j hj (by omega)
    have hr : weight (run s j).pos = B ∨ weight (run s j).pos = B+13 →
        weight (run s j).pos % 2 ≠ axisParity s := by
      intro hrim
      by_cases ht : j=M+1
      · subst j
        have h := axisParity_run s (M+1)
        unfold axisParity at h ⊢
        rw [hd] at h
        change (weight (run s (M+1)).pos + 1)%2 = _ at h
        omega
      · exact WidthTen.no_fresh_vertical_rim hw hb hg' (by omega) (by omega) hrim
    omega

theorem rectangle_rate (hw : s.pos.1 < X)
    (hb : ClearBand s X B (B+13)) (hg : RectangleGuard s X Y B (B+13) N)
    (he : Y ≤ (run s N).pos.1) :
    34*(Y-X) ≤ (N:Int)+471 := by
  by_cases hxy : X+11 ≤ Y
  · obtain ⟨D,t,_,ht,hy,a⟩ := trim_thirteen hw (by omega) hb hg he
    have h := paid (early:=false) a (by omega) (by intro h; contradiction)
    have := (fee_linear ((run s t).pos.1-(X+11))).1
    omega
  · omega

theorem rectangle_seed (hw : s.pos.1 < X)
    (hb : ClearBand s X B (B+13)) (hg : RectangleGuard s X Y B (B+13) N)
    (he : Y ≤ (run s N).pos.1)
    (hfast : (N:Int)+563 < 38*(Y-X)) :
    ∃ D j, B ≤ D ∧ D ≤ B+3 ∧ j ≤ N ∧ X+11 ≤ (run s j).pos.1 ∧ AtSeed D (run s j) := by
  obtain ⟨D,t,hD,ht,hy,a⟩ := trim_thirteen hw (by omega) hb hg he
  apply Classical.byContradiction
  intro hn
  have hnone : noSeed 13 (X+11) true D s t := by
    rintro _ j hj hx ⟨δ,hδ,hs⟩
    exact hn ⟨D+δ,j,by omega,by omega,by omega,hx,hs⟩
  have h := paid a (by omega) hnone
  have := (fee_linear ((run s t).pos.1-(X+11))).2
  omega

theorem rectangle_standard (hw : s.pos.1 < X)
    (hb : ClearBand s X B (B+13)) (hg : RectangleGuard s X Y B (B+13) N)
    (he : Y ≤ (run s N).pos.1)
    (hfast : (N:Int)+563 < 38*(Y-X)) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  obtain ⟨D,j,_,_,_,_,hy,hd,hm⟩ := rectangle_seed hw hb hg he hfast
  obtain ⟨T,h⟩ := WidthTen.canonical_seed (s:=run s j) rfl hy hd hm
  exact ⟨j+T,WidthTen.standard_of_suffix h⟩

#print axioms trim_thirteen
#print axioms rectangle_rate
#print axioms rectangle_seed
#print axioms rectangle_standard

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

theorem leading_standard {S : Nat} (hf : FiniteSupport s.board)
  (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+13) :
  (∀ C : Int, ∃ n : Nat, (n:Int)+C < 38*(run s n).pos.1) → ∃ T, StandardHighwayFrom s T (2,-2) := by
  intro h
  let u := run s S
  obtain ⟨X,hx,hw⟩ := DiagonalStrip.fresh_east_cut (finiteSupport_run s hf S)
  obtain ⟨n,hn⟩ := h (max (563+38*X) (38*s.pos.1+19*((S:Int)+1)))
  have hm : S ≤ n := by
    have := WidthTen.crossing_displacement s n
    omega
  have hp : run u (n-S) = run s n := by
    dsimp only [u]
    rw [←run_add,Nat.add_sub_of_le hm]
  have hb : ClearBand u X B (B+13) := fun p hX _ _ => hw p hX
  have hg : RectangleGuard u X (run s n).pos.1 B (B+13) (n-S) := by
    intro i _ _ _
    dsimp only [u]
    rw [←run_add]
    exact hs _ (by omega)
  obtain ⟨T,hT⟩ := rectangle_standard hx hb hg (by rw [hp]; omega) (by omega)
  exact ⟨S+T,WidthTen.standard_of_suffix hT⟩

theorem east_envelope {S : Nat} (hf : FiniteSupport s.board)
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+13) :
    ∃ C : Int, ∀ n : Nat, 38*(run s n).pos.1 ≤ (n:Int)+C := by
  apply Classical.byContradiction
  intro hn
  have hlead : ∀ C : Int, ∃ n : Nat, (n:Int)+C < 38*(run s n).pos.1 := by
    intro C
    apply Classical.byContradiction
    intro hno
    exact hn ⟨C,fun n => Int.le_of_not_gt (fun h => hno ⟨n,h⟩)⟩
  obtain ⟨t,ht⟩ := leading_standard hf hs hlead
  apply hn
  refine ⟨38*s.pos.1+19*((t:Int)+105),?_⟩
  intro n
  by_cases hnt : t ≤ n
  · let k := (n-t)/104
    have hb := blocks ht.1 (Nat.le_refl t) k
    change (run s (t+104*k)).pos.1 = (run s t).pos.1+(k:Int)*2 at hb
    have hi := WidthTen.crossing_displacement s t
    have hj := WidthTen.crossing_displacement (run s (t+104*k)) (n-(t+104*k))
    have hk : t+104*k ≤ n ∧ n < t+104*k+104 := by dsimp [k]; omega
    rw [←run_add,Nat.add_sub_of_le hk.1] at hj
    omega
  · have := WidthTen.crossing_displacement s n
    omega

theorem envelope {S : Nat} (hf : FiniteSupport s.board)
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+13) :
    ∃ C : Int, ∀ n : Nat, 38*((run s n).pos.1.natAbs:Int) ≤ (n:Int)+C := by
  obtain ⟨P,hpos⟩ := east_envelope hf hs
  have hrot (n : Nat) (hn : S ≤ n) :
      -B-13 ≤ weight (run (rotateState .south s) n).pos ∧
      weight (run (rotateState .south s) n).pos ≤ -B-13+13 := by
    rw [rotate_run]
    obtain ⟨hlo,hhi⟩ := hs n hn
    change -B-13 ≤ -(run s n).pos.1 + -(run s n).pos.2 ∧
      -(run s n).pos.1 + -(run s n).pos.2 ≤ -B-13+13
    unfold weight at hlo hhi
    omega
  obtain ⟨Q,hneg⟩ := east_envelope (finiteSupport_rotate hf .south) hrot
  refine ⟨max P Q,?_⟩
  intro n
  specialize hpos n
  specialize hneg n
  rw [rotate_run] at hneg
  change 38*(-(run s n).pos.1) ≤ (n:Int)+Q at hneg
  omega

theorem periodic_rate {P T S : Nat} {v : Point} (hf : FiniteSupport s.board)
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+13)
    (h : HighwayFrom s T P v) : 38*v.1.natAbs ≤ P := by
  obtain ⟨C,hC⟩ := envelope hf hs
  apply Classical.byContradiction
  intro hfast
  let k := ((T:Int)+C+38*((run s T).pos.1.natAbs:Int)).toNat+1
  have hn := Int.mul_le_mul_of_nonneg_left
    (show (P:Int)+1 ≤ 38*(v.1.natAbs:Int) by omega) (show (0:Int) ≤ (k:Int) by omega)
  rw [Int.mul_add,Int.mul_one,Int.mul_comm (k:Int) (P:Int),
    ←Int.mul_assoc,Int.mul_comm (k:Int) 38,Int.mul_assoc] at hn
  specialize hC (T+P*k)
  rw [show ((T+P*k:Nat):Int) = (T:Int)+(P:Int)*(k:Int) by simp only [Int.natCast_add,Int.natCast_mul],
    blocks h (Nat.le_refl T) k] at hC
  have hmul : ((k:Int)*v.1).natAbs = k * v.1.natAbs := by simp [Int.natAbs_mul]
  have hh : (((k:Int)*v.1).natAbs:Int) = (k:Int)*(v.1.natAbs:Int) := by
    rw [hmul,Int.natCast_mul]
  dsimp only [k] at *
  omega

#print axioms east_envelope
#print axioms envelope
#print axioms periodic_rate

end LangtonsAnt.WhiteBarrier.SubDelay.Twelve
