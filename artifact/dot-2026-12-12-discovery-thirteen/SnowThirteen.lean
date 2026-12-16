import SnowErased
import SnowFare

/-!
# Counting positive turns at repeat queries

A loop erasure consumes the second query j of the knot and
all queries strictly between i and j. The sign at i may
change, but i is fresh on both paths. At each retained
later query, repetition can be lost but not introduced.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path
variable {s : Path} {i n : Nat}

def positive (b : Bool) : Int := if b then 0 else 1

theorem positive_range (b : Bool) : 0≤positive b ∧ positive b≤1 := by
  cases b <;> decide

def opening (s : Path) := positive (s.b 0)

noncomputable def twice (s : Path) (k : Nat) : Int := if s.b k then 0 else s.back k

noncomputable def twiceSum (s : Path) (N : Nat) := total N s.twice

theorem twice_nonneg (s : Path) (k : Nat) : 0≤s.twice k := by
  unfold twice
  split
  · exact Int.le_refl _
  · exact (s.back_range k).1

theorem twiceSum_nonneg (s : Path) (N : Nat) : 0≤s.twiceSum N :=
  total_nonneg s.twice_nonneg

namespace Knot
variable (h : s.Knot i n)

theorem positives (m : Nat) :
    h.remain.twiceSum (i+1+m)+positive (s.b (i+(n+2)))≤s.twiceSum (i+(n+2)+1+m) := by
  have ht (k : Nat) (_hk : k<m) :
      h.remain.twice (i+1+k)≤s.twice (i+(n+2)+1+k) := by
    rw [show i+(n+2)+1+k=i+1+k+(n+2) by omega,twice,twice,(h.after (by omega : i<i+1+k)).2]
    split
    · exact Int.le_refl _
    · exact h.old_tail (by omega)
  have hb (k : Nat) (hk : k<i) : h.remain.twice k≤s.twice k := by
    rw [twice,h.before_unused (by omega : k≤i)]
    split <;> exact s.twice_nonneg k
  have he (hm : 0<m) : h.remain.twice (i+1)+0≤s.twice (i+(n+2)+1) := by
    rw [Int.add_zero]
    exact ht 0 hm
  have hh := ledger (f:=h.remain.twice) (g:=s.twice) (i:=i) (n:=n) (m:=m) (x:=0)
    hb s.twice_nonneg ht (fun _ => Int.le_refl _) he
  have hz : h.remain.twice i=0 := by
    rw [twice,h.before_unused (Nat.le_refl i)]
    split <;> rfl
  have hot : s.Old (i+(n+2)) := ⟨i,by omega,h.again.symm⟩
  have hu : s.twice (i+(n+2))=positive (s.b (i+(n+2))) := by
    rw [twice,back,ite_eq_left hot,positive]
  rw [hz,hu] at hh
  have := s.twice_nonneg i
  unfold twiceSum
  omega

theorem first_simple : h.remain.Simple (i+1) := by
  intro a b hab hb
  rw [h.before_pos (by omega : a≤i),h.before_pos (by omega : b≤i)]
  exact h.clear _ _ hab (by omega)

end Knot

/-- Different signs and opposite departures force identical arrivals. -/
theorem same_incoming (d e : Direction) (a b : Bool)
    (he : axis (turn a d)=axis (turn b e)) (hd : turn a d≠turn b e) (hb : a≠b) :
    d=e := by
  cases a <;> cases b <;> cases d <;> cases e <;>
    simp [axis,turn,Direction.right,Direction.left] at he hd hb ⊢

theorem previous {u v : Nat} (hp : s.p (u+1)=s.p (v+1))
    (he : axis (s.d (u+1))=axis (s.d (v+1))) (hd : s.d (u+1)≠s.d (v+1))
    (hb : s.b (u+1)≠s.b (v+1)) : s.p u=s.p v := by
  rw [s.bend,s.bend] at he hd
  have hh := same_incoming _ _ _ _ he hd hb
  rw [s.walk,s.walk,hh] at hp
  have hc (p q : Point) (d : Direction) (h : move p d=move q d) : p=q := by
    obtain ⟨x,y⟩ := p
    obtain ⟨a,b⟩ := q
    cases d <;> simp [move] at h ⊢ <;> omega
  exact hc _ _ _ hp

include s in
theorem Knot.first_only (h : s.Knot i n) (hd : s.d i≠s.d (i+(n+2)))
    (hb : s.b i≠s.b (i+(n+2))) : i=0 := by
  cases i with
  | zero => rfl
  | succ k =>
    have hp := previous (s:=s) (u:=k) (v:=k+1+(n+1))
      h.again.symm h.equiaxial hd hb
    exact (h.clear k _ (by omega) (by omega) hp).elim

#print axioms Knot.positives
#print axioms Knot.first_simple
#print axioms previous
#print axioms Knot.first_only
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path

/-!
# The repeated-query potential

For any alternating path, subtract 10 per repeat, 8 per
white-white defect, 6 per repeated white query and 2 for a
white first turn from three times the signed turn count.
The comparison is stable under erasure except possibly when
the last query is erased. In that case the remainder is
already simple, so this extra two can be spent only once.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path
variable {s : Path} {i n : Nat}

noncomputable def energy (s : Path) (N : Nat) : Int :=
  3*s.turns N-10*s.spent N-8*s.faults N-6*s.twiceSum N-2*s.opening

theorem energy_le (s : Path) (N : Nat) : s.energy N≤3*s.turns N := by
  have := s.spent_nonneg N
  have := s.twiceSum_nonneg N
  have : 0≤s.faults N := total_nonneg (fun j => (s.fee_range N j).1)
  have : 0≤s.opening := (positive_range _).1
  unfold energy
  omega

namespace Knot
variable (h : s.Knot i n)

theorem unchanged (he : s.d i=s.d (i+(n+2))) : h.remain.opening=s.opening := by
  unfold opening
  cases i with
  | zero =>
    rw [h.join_bit,fix,swap,ite_eq_left he]
  | succ k =>
    rw [(h.start (Nat.zero_lt_succ k)).2]

theorem lower (ha : s.b i=false) :
    h.remain.opening≤s.opening := by
  unfold opening
  cases i with
  | zero =>
    rw [ha]
    exact (positive_range _).2
  | succ k =>
    rw [(h.start (Nat.zero_lt_succ k)).2] <;> exact Int.le_refl _

theorem seam_bill (m : Nat) :
    12+3*h.adjustment+8*h.remain.fee (i+1+m) i+2*h.remain.opening≤
    10+10*h.extra m+8*s.fee (i+(n+2)+1+m) i+8*s.fee (i+(n+2)+1+m) (i+(n+2))+
    6*positive (s.b (i+(n+2)))+2*s.opening+(if m=0 then 2 else 0) := by
  have hf := h.remain.fee_range (i+1+m) i
  have h₁ := s.fee_range (i+(n+2)+1+m) i
  have h₂ := s.fee_range (i+(n+2)+1+m) (i+(n+2))
  have ho : 0≤s.opening := (positive_range _).1
  have hn : h.remain.opening≤1 := (positive_range _).2
  have hp := positive_range (s.b (i+(n+2)))
  by_cases he : s.d i=s.d (i+(n+2))
  · have hc : h.adjustment=0 := by
      unfold adjustment fix swap
      rw [ite_eq_left he,ite_eq_left he]
      omega
    have := h.unchanged he
    by_cases hm : 0<m
    · have hx : h.extra m=1 := ite_eq_left ⟨he,hm⟩
      rw [ite_eq_right (by omega : m≠0)]
      omega
    have hx : h.extra m=0 := ite_eq_right (fun a => hm a.2)
    have hno : ¬h.remain.Due (i+1+m) i := by
      rintro ⟨t,ht,ht',_⟩
      omega
    have hz : h.remain.fee (i+1+m) i=0 := ite_eq_right (fun a => hno a.2)
    rw [ite_eq_left (by omega : m=0)]
    omega
  have hx : h.extra m=0 := ite_eq_right (fun a => he a.1)
  have hc : h.adjustment=2*weight (s.b i)+2*weight (s.b (i+(n+2))) := by
    unfold adjustment fix swap
    rw [ite_eq_right he,ite_eq_right he]
    cases s.b i <;> cases s.b (i+(n+2)) <;> decide
  have hj : h.remain.b i=(!s.b i) := by
    rw [h.join_bit]
    exact ite_eq_right he
  have : (0:Int)≤(if m=0 then 2 else 0) := by split <;> omega
  rw [hc]
  cases ha : s.b i with
  | false =>
    have hz := missing (s:=h.remain) (k:=i) (by rw [hj,ha] <;> rfl) (i+1+m)
    cases hb : s.b (i+(n+2)) with
    | false =>
      have hh : s.fee (i+(n+2)+1+m) i=1 := ite_eq_left ⟨ha,h.due_join m hb⟩
      have := h.lower ha
      have : weight false=1 := rfl
      have : positive false=1 := rfl
      omega
    | true =>
      have hi := h.first_only he (by rw [ha,hb];decide)
      have hm : h.remain.opening=0 := by
        unfold opening
        rw [←hi,hj,ha]
        rfl
      have hh : s.opening=1 := by
        unfold opening
        rw [←hi,ha]
        rfl
      have : weight false=1 := rfl
      have : weight true= -1 := rfl
      have : positive true=0 := rfl
      omega
  | true =>
    cases hb : s.b (i+(n+2)) with
    | false =>
      have hg : h.remain.fee (i+1+m) i≤s.fee (i+(n+2)+1+m) (i+(n+2)) :=
        fee_in (by rw [hj,ha,hb] <;> rfl) (h.due_tail (Nat.le_refl i))
      have : weight false=1 := rfl
      have : weight true= -1 := rfl
      have : positive false=1 := rfl
      omega
    | true =>
      have : weight true= -1 := rfl
      have : positive true=0 := rfl
      omega

theorem energy_step (m : Nat) :
    s.energy (i+(n+2)+1+m)≤h.remain.energy (i+1+m)+(if m=0 then 2 else 0) := by
  have := h.seams m
  have := h.closure.four
  have := h.seam_bill m
  have := h.fees m
  have := h.pay m
  have := h.positives m
  unfold energy
  omega

end Knot

theorem reduce (s : Path) (N : Nat) :
    ∃ c : Path, ∃ m, c.Simple m ∧ Supported c m s N ∧ s.energy N≤3*c.turns m+2 := by
  induction N using Nat.strongRecOn generalizing s with
  | ind N ih =>
    rcases knot_or_simple s N with hs | ⟨i,n,k,rfl,h⟩
    · have := s.energy_le N
      exact ⟨s,N,hs,fun j hj => ⟨j,hj,rfl⟩,by omega⟩
    have hh := h.energy_step k
    by_cases he : k=0
    · subst k
      rw [ite_eq_left rfl] at hh
      change s.energy (i+(n+2)+1+0)≤h.remain.energy (i+1)+2 at hh
      have := h.remain.energy_le (i+1)
      exact ⟨h.remain,i+1,h.first_simple,h.covered 0,by omega⟩
    rw [ite_eq_right he] at hh
    obtain ⟨c,m,hs,hp,hhi⟩ := ih (i+1+k) (by omega) h.remain
    exact ⟨c,m,hs,hp.chain (h.covered k),by omega⟩

#print axioms energy_le
#print axioms Knot.seam_bill
#print axioms Knot.energy_step
#print axioms reduce
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path

/-!
# Discovery imbalance through nonphysical intermediate paths

The physical path has zero initial defect. Its exact signed
first-visit sum T+R−2Q is antisymmetric under reflection; Q
counts positive turns on repeat queries.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding
namespace Path
variable {s : Path}

noncomputable def clearGain (s : Path) (N : Nat) :=
  s.turns N+s.spent N-2*s.twiceSum N

theorem twice_reflect (s : Path) (N : Nat) :
    s.reflected.twiceSum N+s.twiceSum N=s.spent N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have ha := s.spent_flip (N+1)
    have hb := s.spent_flip N
    unfold spent at ha hb ih ⊢
    unfold twiceSum at ih ⊢
    rw [total,total,total]
    rw [total,total] at ha
    change total N s.reflected.twice + (if !s.b N then 0 else s.reflected.back N) +
      (total N s.twice + (if s.b N then 0 else s.back N))=_
    cases s.b N <;> simp <;> omega

theorem clear_flip (s : Path) (N : Nat) :
    s.reflected.clearGain N= -s.clearGain N := by
  have := s.twice_reflect N
  unfold clearGain
  rw [s.opposite,s.spent_flip]
  omega

theorem Clean.clear_upper (h : s.Clean) (N : Nat) :
    ∃ c : Path, ∃ m, c.Simple m ∧ Supported c m s N ∧
      3*s.clearGain N≤3*c.turns m+13*s.spent N+4 := by
  obtain ⟨c,m,hc,hp,he⟩ := s.reduce N
  unfold energy at he
  rw [h.zero N] at he
  have : s.opening≤1 := (positive_range _).2
  unfold clearGain
  exact ⟨c,m,hc,hp,by omega⟩

theorem Clean.clear_abs (h : s.Clean) (N : Nat) :
    ∃ c : Path, ∃ m, c.Simple m ∧ Supported c m s N ∧
      3*((s.clearGain N).natAbs:Int)≤3*((c.turns m).natAbs:Int)+13*s.spent N+4 := by
  by_cases ht : 0≤s.clearGain N
  · obtain ⟨c,m,hc,hp,he⟩ := h.clear_upper N
    exact ⟨c,m,hc,hp,by omega⟩
  obtain ⟨c,m,hc,hp,he⟩ := h.reflect.clear_upper N
  rw [s.clear_flip,s.spent_flip] at he
  refine ⟨c.reflected,m,c.reflect_simple hc,hp.unflip,?_⟩
  rw [c.opposite]
  omega

#print axioms twice_reflect
#print axioms clear_flip
#print axioms Clean.clear_abs
end Path

namespace Thirteen
open Survey

theorem exact_gain (s : State) (N : Nat) : (orbit s).clearGain N=Stream.gain s N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    let c := orbit s
    have hg : c.clearGain (N+1)=c.clearGain N+
        weight (readColor s N)+c.back N-2*c.twice N := by
      have hh : c.turns (N+1)=c.turns N+weight (readColor s N) := rfl
      have hs : c.spent (N+1)=c.spent N+c.back N := rfl
      have hq : c.twiceSum (N+1)=c.twiceSum N+c.twice N := rfl
      unfold Path.clearGain
      rw [hh,hs,hq]
      omega
    have hb : c.back N+(reach s (N+1):Int)=(reach s N:Int)+1 := by
      have hh := Erased.repeat_count s (N+1)
      have hs : (orbit s).spent (N+1)=(orbit s).spent N+c.back N := rfl
      rw [hs,Erased.repeat_count] at hh
      omega
    change c.clearGain N=Stream.gain s N at ih
    change c.clearGain (N+1)=_
    rw [hg,ih]
    have ht : c.twice N=(if readColor s N then 0 else c.back N) := rfl
    rw [ht]
    cases he : Survey.fresh s N with
    | false =>
      obtain ⟨hr,hg'⟩ := Stream.exempt he
      rw [hg']
      cases readColor s N <;> simp [weight] <;> omega
    | true =>
      obtain ⟨hr,hg'⟩ := Stream.paid he
      rw [hg']
      cases readColor s N <;> simp [weight] <;> omega

theorem first_colors (s : State) (N : Nat) :
    let V := reach s N
    let R := N-V
    let D := 3*(2*(white s N:Int)-(V:Int)).natAbs-13*R-4
    D*D≤36*V+216 := by
  obtain ⟨c,m,hs,hp,hb⟩ := (Erased.clean s).clear_abs N
  rw [Erased.repeat_count,exact_gain] at hb
  have hl := Erased.sublength hs hp
  have hs' := Compass.absolute c hs
  have ht : 3*(Stream.gain s N).natAbs-13*(N-reach s N)-4≤3*(c.turns m).natAbs := by
    have := size s N
    omega
  refine Nat.le_trans (Nat.mul_le_mul ht ht) ?_
  rw [Nat.mul_assoc 3 (c.turns m).natAbs,Nat.mul_left_comm (c.turns m).natAbs 3 _]
  omega

#print axioms exact_gain
#print axioms first_colors
end Thirteen
end LangtonsAnt.Oblique.Clock.Snow.Winding

/-!
# The affine discovery law from the 13/16 boundary

The 13R estimate reduces the known sufficient time coefficient
without changing the necessary active-ink coefficient. The
argument places no limit on the number of repeat queries.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Thirteen
open Survey
variable {p q a V R B X : Nat}

theorem square (hs : (3*V-6*B-13*R-4)*(3*V-6*B-13*R-4)≤36*V+216)
    (hc : 3*V≤5*R+8*B+17) :
    let Z := 3*V-6*B-13*R-4
    Z*Z≤111*B+517 := by
  let Z := 3*V-6*B-13*R-4
  change Z*Z≤111*B+517
  change Z*Z≤36*V+216 at hs
  by_cases hh : Z=0
  · rw [hh];omega
  have ht : 3*V=6*B+13*R+4+Z := by unfold Z at *;omega
  omega

theorem active (s : State) (N B : Nat) (hb : reach s N≤white s N+B) :
    let V := reach s N
    let R := N-V
    let Z := 3*V-6*B-13*R-4
    Z*Z≤111*B+517 := by
  have hc := ceiling checked s N
  have h : 3*reach s N-6*B-13*(N-reach s N)-4≤
      3*(2*(white s N:Int)-(reach s N:Int)).natAbs-13*(N-reach s N)-4 := by omega
  exact square (Nat.le_trans (Nat.mul_le_mul h h) (first_colors s N)) (by omega)

theorem absorb (u : Nat) (h : X*X≤111*B+517) :
    u*X≤3*B+10*(u*u)+13 := by
  have ht := Fare.product (19*u) X
  rw [Nat.mul_assoc 19 u X,Nat.mul_assoc 19 u (19*u),Nat.mul_left_comm u 19 u] at ht
  omega

def offset (u : Nat) := (10*(u*u)+4*u+13)/3

theorem endpoint (u : Nat) (h : (3*V-6*B-13*R-4)*(3*V-6*B-13*R-4)≤111*B+517) :
    3*(u*V)≤13*(u*R)+3*((2*u+1)*B)+3*offset u+2 := by
  have ha := absorb (X:=3*V-6*B-13*R-4) u h
  have hh := Nat.mul_le_mul_left u
    (show 3*V≤6*B+13*R+4+(3*V-6*B-13*R-4) by omega)
  rw [Nat.mul_add,Nat.mul_add u (6*B+13*R),Nat.mul_add u (6*B),
    Nat.mul_left_comm u 3 V,Nat.mul_left_comm u 6 B,Nat.mul_left_comm u 13 R,
    Nat.mul_comm u 4] at hh
  rw [Nat.succ_mul (2*u) B,Nat.mul_assoc 2 u B]
  unfold offset
  omega

theorem upper (hp : 13*(q-p)≤3*p) (ha : 2*(q-p)<a) :
    Fare.Active p q a (offset (q-p)) := by
  intro s N B hb
  let V := reach s N
  let R := N-V
  let u := q-p
  have he := endpoint (V:=V) (R:=R) (B:=B) u (active s N B hb)
  have hq := Nat.mul_le_mul_right V (show q≤p+u by unfold u;omega)
  have hr := Nat.mul_le_mul_right R (show 13*u≤3*p from hp)
  have hi := Nat.mul_le_mul_right B (show 2*u+1≤a from ha)
  have hn : p*N=p*V+p*R := by
    rw [←Nat.mul_add,show V+R=N by unfold R V;have := size s N;omega]
  rw [Nat.add_mul] at hq
  rw [Nat.mul_assoc 13 u R,Nat.mul_assoc 3 p R] at hr
  change q*V≤p*N+a*B+offset u
  omega

theorem active_iff (hp : 13*q≤16*p) :
    (∃ C, Fare.Active p q a C) ↔ q≤p ∨ 2*(q-p)<a := by
  refine ⟨fun ⟨_,h⟩ => Fare.necessary h.finite,?_⟩
  rintro (h|h)
  · exact ⟨0,Fare.free h⟩
  exact ⟨_,upper (by omega) h⟩

theorem exists_iff (hp : 13*q≤16*p) :
    (∃ C, Spiral.Price p q a C) ↔ q≤p ∨ 2*(q-p)<a := by
  refine ⟨fun ⟨_,h⟩ => Fare.necessary h,?_⟩
  intro h
  obtain ⟨C,hc⟩ := (active_iff hp).mpr h
  exact ⟨C,hc.finite⟩

theorem boundary_iff (u a : Nat) :
    (∃ C, Spiral.Price (13*u) (16*u) a C) ↔ u=0 ∨ 6*u<a := by
  rw [exists_iff (by omega)]
  omega

#print axioms square
#print axioms active
#print axioms absorb
#print axioms endpoint
#print axioms upper
#print axioms active_iff
#print axioms exists_iff
#print axioms boundary_iff
end LangtonsAnt.Oblique.Clock.Snow.Winding.Thirteen
