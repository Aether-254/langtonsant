import SnowExtraRepeat

/-!
# Only opposite departures matter for a white-white defect

A defect records two consecutive queries at one site with
white reads and unequal departures. A newly created defect at
the seam is never free: if it could not already be charged at
the last occurrence, the returning edge forces a second repeat
to disappear. This statement applies even to erased paths with
no board realizing their colors.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path
section
open Classical
variable {s : Path} {i n k m N : Nat}

def OppDue (s : Path) (N k : Nat) :=
  ∃ t, k<t ∧ t<N ∧ s.p t=s.p k ∧ s.b t=false ∧ s.d t≠s.d k ∧
    ∀ l, k<l → l<t → s.p l≠s.p k

noncomputable def writ (s : Path) (N k : Nat) : Int :=
  if s.b k=false ∧ s.OppDue N k then 1 else 0

noncomputable def cards (s : Path) (N : Nat) := total N (s.writ N)

theorem writ_range (s : Path) (N k : Nat) : 0≤s.writ N k ∧ s.writ N k≤1 := by
  unfold writ;split <;> omega

theorem writ_in {x y : Path} {M N j k : Nat}
    (hb : x.b j=y.b k) (h : x.OppDue M j → y.OppDue N k) :
    x.writ M j≤y.writ N k := by
  have := y.writ_range N k
  unfold writ
  rw [hb]
  split
  next hh => rw [ite_eq_left ⟨hh.1,h hh.2⟩];omega
  next => exact this.1

theorem missing_writ {s : Path} (hb : s.b k=true) (N : Nat) : s.writ N k=0 := by
  simp [writ,hb]

theorem cards_le (s : Path) (N : Nat) : s.cards N≤s.faults N := by
  apply total_dominated
  intro k _
  have := (s.fee_range N k).1
  unfold writ
  split
  next hh =>
    obtain ⟨ha,t,ht,ht',he,hb,_,hf⟩ := hh
    have hd : s.Due N k := ⟨t,ht,ht',he,hb,hf⟩
    rw [fee,ite_eq_left ⟨ha,hd⟩]
    exact Int.le_refl _
  next => exact this

namespace Knot
variable (h : s.Knot i n)

theorem upstream (hk : k<i) : h.remain.d k=s.d k := by simp [remain,hk]

theorem downstream (hk : i≤k) : h.remain.d k=s.d (k+(n+2)) := by
  simp [remain,Nat.not_lt.mpr hk]

theorem opp_tail (hk : i≤k)
    (h₀ : h.remain.OppDue (i+1+m) k) : s.OppDue (i+(n+2)+1+m) (k+(n+2)) := by
  obtain ⟨t,ht,ht',he,hb,hd,hf⟩ := h₀
  rw [h.tail_pos hk,h.tail_pos (by omega : i≤t)] at he
  rw [h.downstream hk,h.downstream (by omega : i≤t)] at hd
  rw [(h.after (by omega : i<t)).2] at hb
  refine ⟨t+(n+2),by omega,by omega,he,hb,hd,?_⟩
  intro l hl hl'
  have hh := hf (l-(n+2)) (by omega) (by omega)
  rw [h.tail_pos hk,h.tail_pos (by omega : i≤l-(n+2)),Nat.sub_add_cancel (by omega : n+2≤l)] at hh
  exact hh

theorem opp_before (hk : k<i)
    (h₀ : h.remain.OppDue (i+1+m) k) : s.OppDue (i+(n+2)+1+m) k := by
  obtain ⟨t,ht,ht',he,hb,hd,hf⟩ := h₀
  rw [(h.start hk).1] at he
  by_cases ht₀ : t≤i
  · rw [h.before_pos ht₀] at he
    exact (h.clear k t ht (by omega) he.symm).elim
  rw [(h.after (by omega : i<t)).1] at he
  rw [h.upstream hk,h.downstream (by omega : i≤t)] at hd
  rw [(h.after (by omega : i<t)).2] at hb
  refine ⟨t+(n+2),by omega,by omega,he,hb,hd,?_⟩
  intro l hl hl'
  by_cases hh : l<i+(n+2)
  · exact Ne.symm (h.clear k l hl hh)
  have hh' := hf (l-(n+2)) (by omega) (by omega)
  rw [(h.start hk).1,h.tail_pos (by omega : i≤l-(n+2)),Nat.sub_add_cancel (by omega : n+2≤l)] at hh'
  exact hh'

include h in
theorem opp_join (m : Nat) (hb : s.b (i+(n+2))=false) (hd : s.d i≠s.d (i+(n+2))) :
    s.OppDue (i+(n+2)+1+m) i := by
  refine ⟨i+(n+2),by omega,by omega,h.again,hb,Ne.symm hd,?_⟩
  intro k hk hk'
  exact Ne.symm (h.clear i k hk hk')

theorem writs (m : Nat) :
    h.remain.cards (i+1+m)+s.writ (i+(n+2)+1+m) i+s.writ (i+(n+2)+1+m) (i+(n+2)) ≤
      s.cards (i+(n+2)+1+m)+h.remain.writ (i+1+m) i := by
  have ht (k : Nat) (_hk : k<m) :
      h.remain.writ (i+1+m) (i+1+k)≤s.writ (i+(n+2)+1+m) (i+(n+2)+1+k) := by
    rw [show i+(n+2)+1+k=i+1+k+(n+2) by omega]
    exact writ_in (h.after (by omega : i<i+1+k)).2 (h.opp_tail (by omega : i≤i+1+k))
  have hb (k : Nat) (hk : k<i) : h.remain.writ (i+1+m) k≤s.writ (i+(n+2)+1+m) k :=
    writ_in (h.start hk).2 (h.opp_before hk)
  have he (hm : 0<m) :
      h.remain.writ (i+1+m) (i+1)+0≤s.writ (i+(n+2)+1+m) (i+(n+2)+1) := by
    rw [Int.add_zero]
    exact ht 0 hm
  have hh := ledger (f:=h.remain.writ (i+1+m)) (g:=s.writ (i+(n+2)+1+m))
    (i:=i) (n:=n) (m:=m) (x:=0) hb (fun k => (s.writ_range _ k).1) ht
    (fun _ => Int.le_refl _) he
  rw [Int.add_zero] at hh
  exact hh

theorem due_prior (hb : s.b (i+(n+2))=true)
    (hd : h.remain.OppDue (i+1+m) i) :
    h.remain.spent (i+1+m)+1+h.extra m+1≤s.spent (i+(n+2)+1+m) := by
  obtain ⟨t,ht,ht',he,hw,hg,_⟩ := h.opp_tail (Nat.le_refl i) hd
  exact h.pay_prior (h.prior_hit ht ht' he hg (by rw [hw,hb];decide))

theorem balance (m : Nat) :
    h.remain.spent (i+1+m)+h.remain.cards (i+1+m)+1+h.extra m+
    s.writ (i+(n+2)+1+m) i ≤ s.spent (i+(n+2)+1+m)+s.cards (i+(n+2)+1+m) := by
  have := h.writs m
  have := h.pay m
  have hn := h.remain.writ_range (i+1+m) i
  have hp := s.writ_range (i+(n+2)+1+m) (i+(n+2))
  by_cases hd : h.remain.OppDue (i+1+m) i
  · cases hb : s.b (i+(n+2)) with
    | false =>
      have hg : s.writ (i+(n+2)+1+m) (i+(n+2))=1 :=
        ite_eq_left ⟨hb,h.opp_tail (Nat.le_refl i) hd⟩
      omega
    | true =>
      have := h.due_prior hb hd
      omega
  have hz : h.remain.writ (i+1+m) i=0 := ite_eq_right (fun a => hd a.2)
  omega

end Knot
end
#print axioms cards_le
#print axioms Knot.opp_tail
#print axioms Knot.opp_before
#print axioms Knot.writs
#print axioms Knot.due_prior
#print axioms Knot.balance
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path

/-!
# Four units per repeat for the imbalance on discoveries

On every alternating path charge three units for each repeat,
three for each opposite white-white defect, two for each positive
turn on a repeat and one for a positive turn at the opening.
There is one extra unit at a terminal cut. The retained path at
that cut is already simple.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path
variable {s : Path} {i n : Nat}

noncomputable def energy4 (s : Path) (N : Nat) : Int :=
  s.turns N-3*s.spent N-3*s.cards N-2*s.twiceSum N-s.opening

theorem energy4_le (s : Path) (N : Nat) : s.energy4 N≤s.turns N := by
  have := s.spent_nonneg N
  have := s.twiceSum_nonneg N
  have : 0≤s.cards N := total_nonneg (fun j => (s.writ_range N j).1)
  have : 0≤s.opening := (positive_range _).1
  unfold energy4
  omega

namespace Knot
variable (h : s.Knot i n)

theorem seam4 (m : Nat) :
    4+h.adjustment+h.remain.opening≤
    3+3*h.extra m+3*s.writ (i+(n+2)+1+m) i+2*positive (s.b (i+(n+2)))+
    s.opening+(if m=0 then 1 else 0) := by
  have h₁ := s.writ_range (i+(n+2)+1+m) i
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
  have : (0:Int)≤(if m=0 then 1 else 0) := by split <;> omega
  rw [hc]
  cases ha : s.b i with
  | false =>
    cases hb : s.b (i+(n+2)) with
    | false =>
      have hh : s.writ (i+(n+2)+1+m) i=1 := ite_eq_left ⟨ha,h.opp_join m hb he⟩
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
      have : weight false=1 := rfl
      have : weight true= -1 := rfl
      have : positive false=1 := rfl
      omega
    | true =>
      have : weight true= -1 := rfl
      have : positive true=0 := rfl
      omega

theorem energy4_step (m : Nat) :
    s.energy4 (i+(n+2)+1+m)≤h.remain.energy4 (i+1+m)+(if m=0 then 1 else 0) := by
  have := h.seams m
  have := h.closure.four
  have := h.seam4 m
  have := h.balance m
  have := h.positives m
  unfold energy4
  omega

end Knot

theorem reduce4 (s : Path) (N : Nat) :
    ∃ c : Path, ∃ m, c.Simple m ∧ Supported c m s N ∧ s.energy4 N≤c.turns m+1 := by
  induction N using Nat.strongRecOn generalizing s with
  | ind N ih =>
    rcases knot_or_simple s N with hs | ⟨i,n,k,rfl,h⟩
    · have := s.energy4_le N
      exact ⟨s,N,hs,fun j hj => ⟨j,hj,rfl⟩,by omega⟩
    have hh := h.energy4_step k
    by_cases he : k=0
    · subst k
      rw [ite_eq_left rfl] at hh
      change s.energy4 (i+(n+2)+1+0)≤h.remain.energy4 (i+1)+1 at hh
      have := h.remain.energy4_le (i+1)
      exact ⟨h.remain,i+1,h.first_simple,h.covered 0,by omega⟩
    rw [ite_eq_right he] at hh
    obtain ⟨c,m,hs,hp,hhi⟩ := ih (i+1+k) (by omega) h.remain
    exact ⟨c,m,hs,hp.chain (h.covered k),by omega⟩

#print axioms energy4_le
#print axioms Knot.seam4
#print axioms Knot.energy4_step
#print axioms reduce4
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path

namespace LangtonsAnt.Oblique.Clock.Snow.Winding
namespace Path
variable {s : Path}

theorem Clean.quarter_upper (h : s.Clean) (N : Nat) :
    ∃ c : Path, ∃ m, c.Simple m ∧ Supported c m s N ∧
      s.clearGain N≤c.turns m+4*s.spent N+2 := by
  obtain ⟨c,m,hc,hp,he⟩ := s.reduce4 N
  unfold energy4 at he
  have ht := s.cards_le N
  rw [h.zero N] at ht
  have : s.opening≤1 := (positive_range _).2
  unfold clearGain
  exact ⟨c,m,hc,hp,by omega⟩

theorem Clean.quarter_abs (h : s.Clean) (N : Nat) :
    ∃ c : Path, ∃ m, c.Simple m ∧ Supported c m s N ∧
      ((s.clearGain N).natAbs:Int)≤((c.turns m).natAbs:Int)+4*s.spent N+2 := by
  by_cases ht : 0≤s.clearGain N
  · obtain ⟨c,m,hc,hp,he⟩ := h.quarter_upper N
    exact ⟨c,m,hc,hp,by omega⟩
  obtain ⟨c,m,hc,hp,he⟩ := h.reflect.quarter_upper N
  rw [s.clear_flip,s.spent_flip] at he
  refine ⟨c.reflected,m,c.reflect_simple hc,hp.unflip,?_⟩
  rw [c.opposite]
  omega

#print axioms Clean.quarter_abs
end Path

namespace Quarter
open Survey

theorem first_colors (s : State) (N : Nat) :
    let V := reach s N
    let R := N-V
    let D := (2*(white s N:Int)-(V:Int)).natAbs-4*R-2
    D*D≤4*V+24 := by
  obtain ⟨c,m,hs,hp,hb⟩ := (Erased.clean s).quarter_abs N
  rw [Erased.repeat_count,Thirteen.exact_gain] at hb
  have hl := Erased.sublength hs hp
  have hs' := Compass.absolute c hs
  have ht : (Stream.gain s N).natAbs-4*(N-reach s N)-2≤(c.turns m).natAbs := by
    have := size s N
    omega
  exact Nat.le_trans (Nat.mul_le_mul ht ht) (by omega)

#print axioms first_colors
end Quarter
end LangtonsAnt.Oblique.Clock.Snow.Winding

/-!
# The exact active-ink coefficient at and above 4/5

No slack in the time coefficient is assumed, even when the
number of repeat queries is unbounded. Only the existence of
some intercept is classified here.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Quarter
open Survey
variable {p q a V R B X : Nat}

theorem square (hs : (V-2*B-4*R-2)*(V-2*B-4*R-2)≤4*V+24)
    (hc : 3*V≤5*R+8*B+17) :
    let Z := V-2*B-4*R-2
    7*(Z*Z)+20*Z≤88*B+400 := by
  let Z := V-2*B-4*R-2
  change 7*(Z*Z)+20*Z≤88*B+400
  change Z*Z≤4*V+24 at hs
  by_cases hh : Z=0
  · rw [hh];omega
  have ht : V=2*B+4*R+2+Z := by unfold Z at *;omega
  omega

theorem active (s : State) (N B : Nat) (hb : reach s N≤white s N+B) :
    let V := reach s N
    let R := N-V
    let Z := V-2*B-4*R-2
    7*(Z*Z)+20*Z≤88*B+400 := by
  have hc := ceiling checked s N
  have h : reach s N-2*B-4*(N-reach s N)-2≤
      (2*(white s N:Int)-(reach s N:Int)).natAbs-4*(N-reach s N)-2 := by omega
  exact square (Nat.le_trans (Nat.mul_le_mul h h) (first_colors s N)) (by omega)

def offset (u : Nat) := (1936*(u*u)+352*u+2900)/616

theorem absorb (u : Nat) (h : 7*(X*X)+20*X≤88*B+400) :
    u*X+2*u≤B+offset u := by
  have hq : (7*X+10)*(7*X+10)≤616*B+2900 := by
    rw [Nat.add_mul,Nat.mul_add (7*X),Nat.mul_assoc 7 X (7*X),
      Nat.mul_left_comm X 7 X,Nat.mul_comm (7*X) 10]
    omega
  have ht := Fare.product (44*u) (7*X+10)
  rw [Nat.mul_assoc 44 u (7*X+10),Nat.mul_add u (7*X),
    Nat.mul_left_comm u 7 X,Nat.mul_comm u 10,
    Nat.mul_assoc 44 u (44*u),Nat.mul_left_comm u 44 u] at ht
  unfold offset
  omega

theorem endpoint (u : Nat)
    (h : 7*((V-2*B-4*R-2)*(V-2*B-4*R-2))+20*(V-2*B-4*R-2)≤88*B+400) :
    u*V≤4*u*R+(2*u+1)*B+offset u := by
  have ha := absorb (X:=V-2*B-4*R-2) u h
  have hh := Nat.mul_le_mul_left u (show V≤2*B+4*R+2+(V-2*B-4*R-2) by omega)
  rw [Nat.mul_add,Nat.mul_add u (2*B+4*R),Nat.mul_add u (2*B),
    Nat.mul_left_comm u 2 B,Nat.mul_left_comm u 4 R,Nat.mul_comm u 2] at hh
  rw [Nat.succ_mul (2*u) B,Nat.mul_assoc 4 u R,Nat.mul_assoc 2 u B]
  omega

theorem upper (hp : 4*(q-p)≤p) (ha : 2*(q-p)<a) :
    Fare.Active p q a (offset (q-p)) := by
  intro s N B hb
  let V := reach s N
  let R := N-V
  let u := q-p
  have he := endpoint (V:=V) (R:=R) (B:=B) u (active s N B hb)
  have hq := Nat.mul_le_mul_right V (show q≤p+u by unfold u;omega)
  have hr := Nat.mul_le_mul_right R (show 4*u≤p from hp)
  have hi := Nat.mul_le_mul_right B (show 2*u+1≤a from ha)
  have hn : p*N=p*V+p*R := by
    rw [←Nat.mul_add,show V+R=N by unfold R V;have := size s N;omega]
  rw [Nat.add_mul] at hq
  change q*V≤p*N+a*B+offset u
  omega

theorem active_iff (hp : 4*q≤5*p) :
    (∃ C, Fare.Active p q a C) ↔ q≤p ∨ 2*(q-p)<a := by
  refine ⟨fun ⟨_,h⟩ => Fare.necessary h.finite,?_⟩
  rintro (h|h)
  · exact ⟨0,Fare.free h⟩
  exact ⟨_,upper (by omega) h⟩

theorem exists_iff (hp : 4*q≤5*p) :
    (∃ C, Spiral.Price p q a C) ↔ q≤p ∨ 2*(q-p)<a := by
  refine ⟨fun ⟨_,h⟩ => Fare.necessary h,?_⟩
  intro h
  obtain ⟨C,hc⟩ := (active_iff hp).mpr h
  exact ⟨C,hc.finite⟩

theorem boundary_iff (u a : Nat) :
    (∃ C, Spiral.Price (4*u) (5*u) a C) ↔ u=0 ∨ 2*u<a := by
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
end LangtonsAnt.Oblique.Clock.Snow.Winding.Quarter
