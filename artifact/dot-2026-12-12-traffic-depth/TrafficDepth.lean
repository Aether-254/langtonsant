import PeriodicTerminal

/-!
# Strict nesting of east-entry traffic along a translating ray

Let m>0 be the first drift component, and let X be beyond the entire
preperiod and one more period. At any time t, the number of entries at
X+m is at most the number at X. If the head is west of X+m and the
inner count is positive, the inequality is strict: a visit to X can
be translated into the last P steps, which started west of X.

Iterating bounds the entire historical peak, not just the present
position. At the k-th launch the next translated launch cannot have
been reached yet, so the peak stays below X+k m for a full period.
The argument uses neither a transverse strip nor a period upper bound.
-/

namespace LangtonsAnt.FreshPieces
open EastExcursionReplay

variable {s : State} {T P t i j e : Nat} {v : Point} {X : Int}

/-- A cut lies to the east of the complete initial prefix, including
the first repeat of the pose. -/
def Beyond (s : State) (T P : Nat) (X : Int) : Prop :=
  ∀ j≤T+P, (run s j).pos.1<X

theorem Beyond.mono {Y : Int} (hc : Beyond s T P X) (h : X≤Y) :
    Beyond s T P Y :=
  fun j hj => Int.lt_of_lt_of_le (hc j hj) h

abbrev eastCount (s : State) (t : Nat) (X : Int) : Nat := (eastEntries X s t).length

private theorem count_mono {u : Nat} (s : State) (X : Int) (ht : t≤u) :
    eastCount s t X ≤ eastCount s u X := by
  have hnd : (eastEntries X s t).Nodup := List.filter_sublist.nodup List.nodup_range
  apply hnd.length_le_of_subset
  intro i hi
  obtain ⟨hn,hc⟩ := mem_eastEntries.mp hi
  exact mem_eastEntries.mpr ⟨by omega,hc⟩

private theorem count_tick (hc : Crossing X s e) (ht : t≤e) :
    eastCount s t X + 1 ≤ eastCount s (e+1) X := by
  have hnd : (eastEntries X s t).Nodup := List.filter_sublist.nodup List.nodup_range
  have hd : (e::eastEntries X s t).Nodup :=
    List.nodup_cons.mpr ⟨fun h => by have := (mem_eastEntries.mp h).1; omega,hnd⟩
  have hsub : e::eastEntries X s t ⊆ eastEntries X s (e+1) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact mem_eastEntries.mpr ⟨by omega,hc⟩
    · obtain ⟨hn,h⟩ := mem_eastEntries.mp hi
      exact mem_eastEntries.mpr ⟨by omega,h⟩
  exact hd.length_le_of_subset hsub

theorem Beyond.no_entries (hc : Beyond s T P X) (ht : t≤T+P) :
    eastCount s t X=0 := by
  by_cases h0 : eastCount s t X=0
  · exact h0
  obtain ⟨k,hk⟩ := List.length_pos_iff_exists_mem.mp
    (show 0<(eastEntries X s t).length from Nat.pos_of_ne_zero h0)
  obtain ⟨hk,hx⟩ := mem_eastEntries.mp hk
  exact (Int.not_lt_of_ge hx.2 (hc (k+1) (by omega))).elim

/-- The shifted count is the old count exactly one period earlier,
using truncated subtraction even inside the initial clear prefix. -/
theorem east_count_shift (h : HighwayFrom s T P v) (hm : 0<v.1)
    (hc : Beyond s T P X) (t : Nat) :
    eastCount s t (X+v.1)=eastCount s (t-P) X := by
  by_cases ht : t≤T+P
  · rw [(hc.mono (show X≤X+v.1 by omega)).no_entries ht,hc.no_entries (by omega)]
  have hs := all_far_eastEntries_shift h hm hc (t-(T+P))
  rw [show T+P+(t-(T+P))=t by omega,show T+(t-(T+P))=t-P by omega] at hs
  unfold eastCount
  rw [hs,List.length_map]

theorem east_count_antitone_by_drift (h : HighwayFrom s T P v) (hm : 0<v.1)
    (hc : Beyond s T P X) (t : Nat) :
    eastCount s t (X+v.1) ≤ eastCount s t X := by
  rw [east_count_shift h hm hc]
  exact count_mono s X (by omega)

private theorem recent_visit (h : HighwayFrom s T P v) (hm : 0<v.1) (hp : 0<P)
    (hi : T≤i) (hit : i≤t) (hx : X≤(run s i).pos.1) :
    ∃ j≤t, t<j+P ∧ X≤(run s j).pos.1 := by
  generalize hlen : t-i=k
  induction k using Nat.strongRecOn generalizing i with
  | ind k ih =>
    by_cases ht : t<i+P
    · exact ⟨i,hit,ht,hx⟩
    have hshift := congrArg Prod.fst (h i hi).1
    change (run s (i+P)).pos.1=(run s i).pos.1+v.1 at hshift
    exact ih (t-(i+P)) (by omega) (i:=i+P) (by omega) (by omega) (by omega) rfl

theorem east_count_strict_by_drift (h : HighwayFrom s T P v) (hm : 0<v.1)
    (hp : 0<P) (hc : Beyond s T P X) (ht : (run s t).pos.1<X+v.1)
    (he : 0<eastCount s t X) : eastCount s t (X+v.1)<eastCount s t X := by
  obtain ⟨e,he'⟩ := List.length_pos_iff_exists_mem.mp he
  obtain ⟨helt,hcross⟩ := mem_eastEntries.mp he'
  have heast : X≤(run s (e+1)).pos.1 := hcross.2
  have hfar : T+P<e+1 :=
    Nat.lt_of_not_ge (fun hle => Int.not_lt_of_ge heast (hc _ hle))
  obtain ⟨j,hj,hj',hhigh⟩ := recent_visit (t:=t) h hm hp (by omega) (by omega) heast
  have hpre := congrArg Prod.fst (h (t-P) (by omega)).1
  change (run s (t-P+P)).pos.1=(run s (t-P)).pos.1+v.1 at hpre
  rw [show t-P+P=t by omega] at hpre
  obtain ⟨k,hk,hk',hkc,_⟩ := entry hhigh (show t-P≤j by omega) (by omega)
  rw [east_count_shift h hm hc]
  exact Nat.le_trans (count_tick hkc hk) (count_mono s X (by omega))

theorem east_count_at_depth (h : HighwayFrom s T P v) (hm : 0<v.1)
    (hp : 0<P) (hc : Beyond s T P X) (ht : (run s t).pos.1<X+v.1) (j : Nat) :
    eastCount s t (X+(j:Int)*v.1) ≤ eastCount s t X - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj := Int.mul_nonneg (Int.natCast_nonneg j) (Int.le_of_lt hm)
    have hc' := hc.mono (show X≤X+(j:Int)*v.1 by omega)
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul,←Int.add_assoc]
    by_cases hzero : 0<eastCount s t (X+(j:Int)*v.1)
    · have hs := east_count_strict_by_drift h hm hp hc' (by omega) hzero
      omega
    · have hs := east_count_antitone_by_drift h hm hc' t
      omega

theorem peak_of_no_entries (hs : s.pos.1<X) (hc : eastCount s t X=0)
    (hi : i≤t) : (run s i).pos.1<X := by
  apply Int.lt_of_not_ge
  intro he
  obtain ⟨k,hk,hk',hkc,_⟩ := entry he (Nat.zero_le i) hs
  have htick := count_tick hkc hk
  have hle := count_mono s X (show k+1≤t by omega)
  omega

/-- The entire ray at a fixed time is also the one-cut history at
successive period lags. -/
theorem east_count_iteration (h : HighwayFrom s T P v) (hm : 0<v.1)
    (hc : Beyond s T P X) (t j : Nat) :
    eastCount s t (X+(j:Int)*v.1)=eastCount s (t-j*P) X := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    have hj := Int.mul_nonneg (Int.natCast_nonneg j) (Int.le_of_lt hm)
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul,←Int.add_assoc,
      east_count_shift h hm (hc.mono (by omega)),ih,Nat.sub_sub,Nat.succ_mul,Nat.add_comm P]

/-- At least min(j,n) of the n launches lie in the last j periods. -/
theorem east_entry_recency (h : HighwayFrom s T P v) (hm : 0<v.1)
    (hp : 0<P) (hc : Beyond s T P X) (ht : (run s t).pos.1<X+v.1) (j : Nat) :
    eastCount s (t-j*P) X + min j (eastCount s t X) ≤ eastCount s t X := by
  have hd := east_count_at_depth h hm hp hc ht j
  rw [east_count_iteration h hm hc t j] at hd
  omega

/-- No visit to the half-plane can predate the last n periods. -/
theorem visit_recency (h : HighwayFrom s T P v) (hm : 0<v.1)
    (hp : 0<P) (hc : Beyond s T P X) (ht : (run s t).pos.1<X+v.1)
    (hi : i≤t-eastCount s t X*P) : (run s i).pos.1<X := by
  have hr := east_entry_recency h hm hp hc ht (eastCount s t X)
  exact peak_of_no_entries (hc 0 (Nat.zero_le _)) (by omega) hi

/-- Total east crossings of any finite initial segment of the ray. -/
def rayMass (s : State) (t : Nat) (X m : Int) : Nat → Nat
  | 0 => 0
  | j+1 => eastCount s t X + rayMass s t (X+m) m j

theorem ray_mass_bound (h : HighwayFrom s T P v) (hm : 0<v.1)
    (hp : 0<P) (hc : Beyond s T P X) (ht : (run s t).pos.1<X+v.1) (j : Nat) :
    2 * rayMass s t X v.1 j ≤ eastCount s t X * (eastCount s t X + 1) := by
  induction j generalizing X with
  | zero => simp [rayMass]
  | succ j ih =>
    have hr := ih (hc.mono (show X≤X+v.1 by omega)) (by omega)
    have hw := east_count_antitone_by_drift h hm hc t
    rw [rayMass]
    by_cases hz : eastCount s t X = 0
    · rw [show eastCount s t (X+v.1)=0 by omega] at hr
      rw [hz];omega
    have hs := east_count_strict_by_drift h hm hp hc ht (by omega)
    have hl := Nat.mul_le_mul_left (eastCount s t (X+v.1)) (show eastCount s t (X+v.1)+1≤eastCount s t X from hs)
    have hu := Nat.mul_le_mul_right (eastCount s t X) (show eastCount s t (X+v.1)+1≤eastCount s t X from hs)
    rw [Nat.add_mul,Nat.one_mul] at hu
    rw [Nat.mul_add (eastCount s t X),Nat.mul_one]
    omega

/-- The entire prefix lies west of the first depth with no traffic.
The head may already be as far east as the last column before X+m. -/
theorem prefix_depth_cap (h : HighwayFrom s T P v) (hm : 0<v.1)
    (hp : 0<P) (hc : Beyond s T P X) (ht : (run s t).pos.1<X+v.1) (hi : i≤t) :
    (run s i).pos.1 < X+(eastCount s t X:Int)*v.1 := by
  have hs : s.pos.1<X := hc 0 (Nat.zero_le _)
  have hj := Int.mul_nonneg (Int.natCast_nonneg (eastCount s t X)) (Int.le_of_lt hm)
  have hz := east_count_at_depth h hm hp hc ht (eastCount s t X)
  exact peak_of_no_entries (by omega) (by omega) hi

/-- At the (k+1)-st entry the k earlier entries account for every
possible visit to the shifted half-plane until this launch repeats. -/
theorem launch_period_count (h : HighwayFrom s T P v) (hm : 0<v.1)
    (hp : 0<P) (hc : Beyond s T P X) (he : Crossing X s e)
    (ht : t≤e+P) (j : Nat) :
    eastCount s t (X+((j:Int)+1)*v.1) ≤ eastCount s e X - j := by
  have hx : (run s e).pos.1<X := Int.lt_of_not_ge he.1
  have hj := Int.mul_nonneg (Int.natCast_nonneg j) (Int.le_of_lt hm)
  have hc' := hc.mono (show X≤X+(j:Int)*v.1 by omega)
  rw [Int.add_mul,Int.one_mul,←Int.add_assoc]
  refine Nat.le_trans (count_mono _ _ ht) ?_
  rw [east_count_shift h hm hc',Nat.add_sub_cancel]
  exact east_count_at_depth h hm hp hc (by omega) j

theorem launch_period_peak (h : HighwayFrom s T P v) (hm : 0<v.1)
    (hp : 0<P) (hc : Beyond s T P X) (he : Crossing X s e)
    (hi : i<e+1+P) :
    (run s i).pos.1 < X+((eastCount s e X:Int)+1)*v.1 := by
  have hs : s.pos.1<X := hc 0 (Nat.zero_le _)
  have hj := Int.mul_nonneg (Int.natCast_nonneg (eastCount s e X)) (Int.le_of_lt hm)
  have hz := launch_period_count h hm hp hc he (Nat.le_refl (e+P)) (eastCount s e X)
  have hb : s.pos.1<X+((eastCount s e X:Int)+1)*v.1 := by rw [Int.add_mul,Int.one_mul];omega
  exact peak_of_no_entries hb (by omega) (by omega : i≤e+P)

theorem board_of_depth_cap {A : Int} (hw : ∀ r : Point, A≤r.1 → s.board r=false)
    (h : ∀ i<t, (run s i).pos.1<A) (r : Point) (hr : A≤r.1) :
    (run s t).board r=false := by
  induction t with
  | zero => exact hw r hr
  | succ t ih =>
    change flip (run s t).board (run s t).pos r=false
    have hne : r≠(run s t).pos := by
      intro he
      have := h t (by omega)
      rw [he] at hr
      omega
    rw [flip_other _ hne]
    exact ih (fun i hi => h i (by omega))

theorem launch_period_ink (h : HighwayFrom s T P v) (hm : 0<v.1)
    (hp : 0<P) (hc : Beyond s T P X) (he : Crossing X s e)
    (hw : ∀ r : Point, X≤r.1 → s.board r=false) (ht : t≤e+1+P)
    (r : Point) (hr : X+((eastCount s e X:Int)+1)*v.1 ≤ r.1) :
    (run s t).board r=false := by
  have hj := Int.mul_nonneg (Int.natCast_nonneg (eastCount s e X)) (Int.le_of_lt hm)
  exact board_of_depth_cap (A:=X+((eastCount s e X:Int)+1)*v.1)
    (fun p he' => hw p (by rw [Int.add_mul,Int.one_mul] at he'; omega))
    (fun i hi => launch_period_peak h hm hp hc he (by omega : i<e+1+P)) r hr

#print axioms east_count_shift
#print axioms east_count_strict_by_drift
#print axioms east_count_at_depth
#print axioms east_count_iteration
#print axioms east_entry_recency
#print axioms visit_recency
#print axioms ray_mass_bound
#print axioms prefix_depth_cap
#print axioms launch_period_count
#print axioms launch_period_peak
#print axioms launch_period_ink

end LangtonsAnt.FreshPieces
