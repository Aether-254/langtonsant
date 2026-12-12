import StripRetreat
import RefinedClock

/-!
# Backtracking among axial records

Every four consecutive sufficiently high, attained records include
a retreat of depth at least three before the next record. The result
uses the fresh half-plane entry lemma, not the clock's speed bound.
In particular there is an unbounded axis with cofinally many such
retreats for every finite-support initial state.
-/

namespace LangtonsAnt.FrontFlux
open FrontClock.Refined

/-- At time i the ant sets a strict east record X; it backs up at least
three columns by time j, before breaking that record and before n. -/
def Dip (s : State) (n : Nat) (X : Int) : Prop :=
  ∃ i j, i < j ∧ j < n ∧ (run s i).pos.1 = X ∧
    (∀ k, k < i → (run s k).pos.1 < X) ∧
    (∀ k, k ≤ j → (run s k).pos.1 ≤ X) ∧ (run s j).pos.1 ≤ X-3

variable {s : State} {n m : Nat} {X Y A : Int}

theorem Dip.prepend (h : Dip (run s m) (n-m) X) (hm : m ≤ n)
    (he : ∀ k, k < m → (run s k).pos.1 < X) :
    Dip s n X := by
  obtain ⟨i,j,hi,hj,hx,hb,ha,hd⟩ := h
  refine ⟨m+i,m+j,by omega,by omega,by rw [run_add,hx],?_,?_,by rw [run_add]; exact hd⟩
  · intro k hk
    by_cases hkm : k < m
    · exact he k hkm
    have := hb (k-m) (by omega)
    rw [← run_add,show m+(k-m)=k by omega] at this
    exact this
  · intro k hk
    by_cases hkm : k < m
    · have := he k hkm; omega
    have := ha (k-m) (by omega)
    rw [← run_add,show m+(k-m)=k by omega] at this
    exact this

theorem Crossing.dip (h : Crossing s m X Y) (hm : m ≤ n) (hd : ¬ Narrow s m X) :
    Dip s n X := by
  simp only [Narrow,Classical.not_forall,Int.not_le] at hd
  obtain ⟨k,hk,hx⟩ := hd
  have hp : 0 < k := by
    by_cases h0 : k = 0
    · rw [h0,run_zero,h.start] at hx; omega
    omega
  exact ⟨0,k,hp,by omega,h.start,by intro j hj; omega,fun j hj => h.first j (by omega),by omega⟩

private theorem next_record (hs : FreshEast s) (hx : s.pos.1 = X)
    (ha : X < (run s n).pos.1) :
    ∃ k Y, k ≤ n ∧ Crossing s k X Y ∧ FreshEast (run s k) ∧
      (run (run s k) (n-k)).pos.1 = (run s n).pos.1 := by
  obtain ⟨k,_,hk,hk',hf,hpre⟩ := fresh_hit (A := X) (s := s)
    (by omega) (fun p hp => hs.2 p (by omega)) ha
  refine ⟨k, (run s k).pos.2, hk,
    ⟨hx,hs.1,fun y => hs.2 (X,y) (by omega),hpre,Prod.ext hk' rfl⟩,hf,?_⟩
  rw [← run_add,show k+(n-k)=n by omega]

theorem fresh_dip (hs : FreshEast s) (hx : s.pos.1 = X)
    (ha : X+4 ≤ (run s n).pos.1) :
    ∃ B, X ≤ B ∧ B ≤ X+3 ∧ Dip s n B := by
  obtain ⟨i,Y,hi,ci,fi,ei⟩ := next_record hs hx (n := n) (by omega)
  have xi : (run s i).pos.1 = X+1 := by rw [ci.arrive]
  obtain ⟨j,Z,hj,cj,fj,ej⟩ := next_record fi xi (n := n-i) (by omega)
  have xj : (run (run s i) j).pos.1 = X+1+1 := by rw [cj.arrive]
  obtain ⟨k,W,hk,ck,fk,ek⟩ := next_record fj xj (n := n-i-j) (by omega)
  have xk : (run (run (run s i) j) k).pos.1 = X+1+1+1 := by rw [ck.arrive]
  obtain ⟨l,V,hl,cl,_,_⟩ := next_record fk xk (n := n-i-j-k) (by omega)
  have hi' (B : Int) (h : X < B) (t) (ht : t < i) : (run s t).pos.1 < B := by
    have := ci.first t ht; omega
  have hj' (B : Int) (h : X+1 < B) (t) (ht : t < j) : (run (run s i) t).pos.1 < B := by
    have := cj.first t ht; omega
  have hk' (B : Int) (h : X+1+1 < B) (t) (ht : t < k) :
      (run (run (run s i) j) t).pos.1 < B := by
    have := ck.first t ht; omega
  rcases ci.fourth_retreat cj ck cl with hd|hd|hd|hd
  · exact ⟨X,by omega,by omega,ci.dip hi hd⟩
  · exact ⟨X+1,by omega,by omega,(cj.dip hj hd).prepend hi (hi' _ (by omega))⟩
  · exact ⟨X+1+1,by omega,by omega,
      ((ck.dip hk hd).prepend hj (hj' _ (by omega))).prepend hi (hi' _ (by omega))⟩
  · exact ⟨X+1+1+1,by omega,by omega,
      (((cl.dip hl hd).prepend hk (hk' _ (by omega))).prepend hj (hj' _ (by omega))).prepend
        hi (hi' _ (by omega))⟩

/-- Local form: crossing five columns beyond the frontier forces a
deep dip from one of the first four new records, before the fifth. -/
theorem dip_window (hs : s.pos.1 ≤ A)
    (hw : ∀ p : Point, A < p.1 → s.board p = false)
    (ha : A+5 ≤ (run s n).pos.1) :
    ∃ B, A < B ∧ B ≤ A+4 ∧ Dip s n B := by
  obtain ⟨k,_,hk,hx,hf,hpre⟩ := fresh_hit (n := n) hs hw (by omega)
  obtain ⟨B,hB,hB',hd⟩ := fresh_dip hf hx (n := n-k) (by
    rw [← run_add,show k+(n-k)=n by omega]
    omega)
  exact ⟨B,by omega,by omega,hd.prepend hk (fun j hj => by have := hpre j hj; omega)⟩

/-- Arbitrarily high east records. -/
def UnboundedEast (s : State) : Prop := ∀ A : Int, ∃ n : Nat, A < (run s n).pos.1

theorem cofinal_dips (hf : FiniteSupport s.board) (hu : UnboundedEast s) :
    ∃ A₀ : Int, ∀ A, A₀ ≤ A → ∃ n B, A < B ∧ B ≤ A+4 ∧ Dip s n B := by
  obtain ⟨A₀,hs,hw⟩ := finite_half_plane hf
  refine ⟨A₀,fun A hA => ?_⟩
  obtain ⟨n,hn⟩ := hu (A+4)
  exact ⟨n,dip_window (A := A) (s := s) (by omega) (fun p hp => hw p (by omega)) (by omega)⟩

private def interval (a b : Int) : List Int :=
  (List.range ((b-a).toNat+1)).map (fun i : Nat => a+i)

private theorem mem_interval {a b x : Int} (h : a ≤ x) (h' : x ≤ b) :
    x ∈ interval a b := by
  unfold interval
  refine List.mem_map.mpr ⟨(x-a).toNat,List.mem_range.mpr ?_,?_⟩ <;> omega

/-- At least one signed axial coordinate is unbounded. -/
theorem some_unbounded_axis (s : State) :
    ∃ r : Direction, UnboundedEast (rotateState r s) := by
  apply Classical.byContradiction
  intro h
  simp only [not_exists,UnboundedEast,Classical.not_forall,Int.not_lt,rotate_run] at h
  obtain ⟨a,ha⟩ := h .south
  obtain ⟨b,hb⟩ := h .north
  obtain ⟨c,hc⟩ := h .west
  obtain ⟨d,hd⟩ := h .east
  let cells := (interval (-a) b).flatMap (fun x => (interval (-c) d).map (fun y => (x,y)))
  obtain ⟨n,hn⟩ := escapes_finite_set s cells
  apply hn
  have hx : -(run s n).pos.1 ≤ a := ha n
  have hy : -(run s n).pos.2 ≤ c := hc n
  exact List.mem_flatMap.mpr ⟨(run s n).pos.1,mem_interval (by omega) (hb n),
    List.mem_map.mpr ⟨(run s n).pos.2,mem_interval (by omega) (hd n),rfl⟩⟩

/-- For every finite-support start, in some fixed orientation, at least
one of every four sufficiently high record levels has a depth-three dip. -/
theorem finite_support_dips (s : State) (hf : FiniteSupport s.board) :
    ∃ r : Direction, ∃ A₀ : Int, ∀ A, A₀ ≤ A →
      ∃ n B, A < B ∧ B ≤ A+4 ∧ Dip (rotateState r s) n B := by
  obtain ⟨r,hu⟩ := some_unbounded_axis s
  exact ⟨r,cofinal_dips (finiteSupport_rotate hf r) hu⟩

/-- A checkable one-period obstruction. The record and the dip may
straddle the chosen phase boundary, hence j < i+P rather than j < T+P.
The last clause is the cyclic strict-record test at phase i. -/
def PhaseDip (s : State) (T P : Nat) (d B : Int) : Prop :=
  ∃ i j, T ≤ i ∧ i < T+P ∧ i < j ∧ j < i+P ∧
    (run s i).pos.1 % d = B % d ∧ (run s j).pos.1 ≤ (run s i).pos.1-3 ∧
    (∀ k, i ≤ k → k ≤ j → (run s k).pos.1 ≤ (run s i).pos.1) ∧
    (∀ k, i ≤ k → k < i+P → (run s k).pos.1 < (run s i).pos.1+d)

variable {T P : Nat} {v : Point} {B : Int}

theorem positive_unbounded (hh : HighwayFrom s T P v) (hv : 0 < v.1) :
    UnboundedEast s := by
  have grow (j : Nat) : (run s T).pos.1+j ≤ (run s (T+j*P)).pos.1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,(hh (T+j*P) (by omega)).1]
      omega
  intro A
  let j := (A+1-(run s T).pos.1).toNat
  have := grow j
  exact ⟨T+j*P,by unfold j at *; omega⟩

private theorem rebase (hh : HighwayFrom s T P v) {i j : Nat}
    (hi : T ≤ i) (hij : i < j) (hj : j < i+P)
    (hb : (run s i).pos.1 % v.1 = B % v.1)
    (hd : (run s j).pos.1 ≤ (run s i).pos.1-3)
    (hm : ∀ k, i ≤ k → k ≤ j → (run s k).pos.1 ≤ (run s i).pos.1)
    (hr : ∀ k, i ≤ k → k < i+P → (run s k).pos.1 < (run s i).pos.1+v.1) :
    PhaseDip s T P v.1 B := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    by_cases h : i < T+P
    · exact ⟨i,j,hi,h,hij,hj,hb,hd,hm,hr⟩
    have hp (k : Nat) (hk : T+P ≤ k) :
        (run s k).pos.1 = (run s (k-P)).pos.1+v.1 := by
      have he := (hh (k-P) (by omega)).1
      rw [show k-P+P=k by omega] at he
      rw [he]
    have he := hp i (by omega)
    rw [he,Int.add_emod_right] at hb
    rw [he,hp j (by omega)] at hd
    refine ih (i-P) (by omega) (j := j-P) (by omega) (by omega) (by omega) hb
      (by omega) ?_ ?_
    · intro k hk hkj
      have ht := hm (k+P) (by omega) (by omega)
      rw [he,(hh k (by omega)).1] at ht
      omega
    · intro k hk hkj
      have ht := hr (k+P) (by omega) (by omega)
      rw [he,(hh k (by omega)).1] at ht
      omega

private theorem prefix_bound (s : State) (N : Nat) :
    ∃ A : Int, ∀ k, k ≤ N → (run s k).pos.1 ≤ A := by
  let l := (List.range (N+1)).map (fun k => (run s k).pos.1)
  have in_l (k : Nat) (hk : k ≤ N) : (run s k).pos.1 ∈ l :=
    List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩
  exact ⟨l.max (List.ne_nil_of_mem (in_l N (by omega))),
    fun k hk => List.le_max_of_mem (in_l k hk)⟩

/-- A single orientation works at all late times. The strict record,
the retreat and a later improvement all occur after the requested time. -/
theorem arbitrarily_late_retreats (s : State) (hf : FiniteSupport s.board) :
    ∃ r : Direction, ∀ N : Nat, ∃ i j k,
      N < i ∧ i < j ∧ j < k ∧
      (rotatePoint r (run s j).pos).1 ≤ (rotatePoint r (run s i).pos).1-3 ∧
      (rotatePoint r (run s i).pos).1 < (rotatePoint r (run s k).pos).1 ∧
      (∀ t, t < i → (rotatePoint r (run s t).pos).1 <
        (rotatePoint r (run s i).pos).1) ∧
      (∀ t, t ≤ j → (rotatePoint r (run s t).pos).1 ≤
        (rotatePoint r (run s i).pos).1) := by
  obtain ⟨r,hu⟩ := some_unbounded_axis s
  obtain ⟨A₀,hA⟩ := cofinal_dips (finiteSupport_rotate hf r) hu
  refine ⟨r,fun N => ?_⟩
  obtain ⟨L,hl⟩ := prefix_bound (rotateState r s) N
  obtain ⟨_,B,hb,_,i,j,hij,_,hx,hpre,hm,hd⟩ := hA (max A₀ L) (by omega)
  obtain ⟨k,hk⟩ := hu B
  have hi : N < i := by
    by_cases he : i ≤ N
    · have := hl i he; omega
    omega
  have hj : j < k := by
    by_cases he : k ≤ j
    · have := hm k he; omega
    omega
  have eq (t) : (rotatePoint r (run s t).pos).1 = (run (rotateState r s) t).pos.1 := by
    rw [rotate_run]; rfl
  simp only [eq]
  exact ⟨i,j,k,hi,hij,hj,by omega,by omega,by rw [hx]; exact hpre,by rw [hx]; exact hm⟩

/-- Every block of four consecutive residue classes modulo positive
eastward drift contains a phase that sets a cyclic record and loses
at least three columns before any higher record. -/
theorem periodic_dips (hf : FiniteSupport s.board) (hh : HighwayFrom s T P v)
    (hv : 0 < v.1) (A : Int) :
    ∃ B, A < B ∧ B ≤ A+4 ∧ PhaseDip s T P v.1 B := by
  obtain ⟨A₀,ha⟩ := cofinal_dips hf (positive_unbounded hh hv)
  obtain ⟨L,hl⟩ := prefix_bound s (T+P)
  let k := (max A₀ L-A).toNat
  have hk : max A₀ L ≤ A+(k:Int)*v.1 := by
    have hg := Int.mul_nonneg (show 0 ≤ (k:Int) by omega) (show 0 ≤ v.1-1 by omega)
    rw [Int.mul_sub,Int.mul_one] at hg
    unfold k at *
    omega
  obtain ⟨n,C,hc,hc',i,j,hij,_,hx,hpre,hm,hd⟩ := ha (A+(k:Int)*v.1) (by omega)
  have hi : T+P < i := by
    by_cases he : i ≤ T+P
    · have := hl i he; omega
    omega
  have hj : j < i+P := by
    by_cases he : i+P ≤ j
    · have := hm (i+P) he
      rw [(hh i (by omega)).1] at this
      omega
    omega
  let B := C-(k:Int)*v.1
  refine ⟨B,by unfold B; omega,by unfold B; omega,
    rebase hh (i := i) (j := j) (by omega) hij hj ?_ (by omega) ?_ ?_⟩
  · rw [hx,show C = B+(k:Int)*v.1 by unfold B; omega,Int.add_mul_emod_self_right]
  · intro a _ h
    have := hm a h
    omega
  · intro a h h'
    have hp := hpre (a-P) (by omega)
    have he := (hh (a-P) (by omega)).1
    rw [show a-P+P=a by omega] at he
    rw [he]
    omega

end LangtonsAnt.FrontFlux
