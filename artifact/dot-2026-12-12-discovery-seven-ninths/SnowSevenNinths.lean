import SnowOpeningDebt

/-!
# Endpoint uniqueness through a splice

Pinned refers only to the queried interval: the unqueried
position at N is unrestricted. In a pinned path no first
knot can consume the first or the last query. Both remain
unique after erasure, independently of any color conditions.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path
variable {s : Path} {i n m N : Nat}

structure Pinned (s : Path) (N : Nat) : Prop where
  lead : ∀ k, 0<k → k<N → s.p k≠s.p 0
  last : ∀ k, k+1<N → s.p k≠s.p (N-1)

theorem Pinned.reflect (hp : s.Pinned N) : s.reflected.Pinned N := by
  constructor
  · intro k hk hk' he
    exact hp.lead k hk hk' (flip_injective he)
  · intro k hk he
    exact hp.last k hk (flip_injective he)

theorem Pinned.no_liability (hp : s.Pinned N) : s.liability N=0 := by
  unfold liability
  apply ite_eq_right
  rintro ⟨_,t,ht,ht',he,_⟩
  exact hp.lead t ht ht' he

namespace Knot
variable (h : s.Knot i n)

include h in
theorem inside (hp : s.Pinned (i+(n+2)+1+m)) : 0<i ∧ 0<m := by
  constructor
  · by_cases hz : i=0
    · subst i
      exact (hp.lead (0+(n+2)) (by omega) (by omega) h.again).elim
    omega
  · by_cases hz : m=0
    · subst m
      have ht := hp.last i (by omega)
      rw [show i+(n+2)+1+0-1=i+(n+2) by omega] at ht
      exact (ht h.again.symm).elim
    omega

theorem pinned (hp : s.Pinned (i+(n+2)+1+m)) : h.remain.Pinned (i+1+m) := by
  obtain ⟨h₀,h₁⟩ := h.inside hp
  constructor
  · intro k hk hk'
    rw [h.before_pos (Nat.zero_le i)]
    by_cases he : k<i
    · rw [(h.start he).1]
      exact hp.lead k hk (by omega)
    rw [h.tail_pos (by omega : i≤k)]
    exact hp.lead (k+(n+2)) (by omega) (by omega)
  · intro k hk
    rw [h.tail_pos (by omega : i≤i+1+m-1),
      show i+1+m-1+(n+2)=i+(n+2)+1+m-1 by omega]
    by_cases he : k<i
    · rw [(h.start he).1]
      exact hp.last k (by omega)
    rw [h.tail_pos (by omega : i≤k)]
    exact hp.last (k+(n+2)) (by omega)

theorem pinned_levy (hp : s.Pinned (i+(n+2)+1+m)) :
    h.remain.levy (i+1+m)=s.levy (i+(n+2)+1+m) := by
  unfold levy opening
  rw [hp.no_liability,(h.pinned hp).no_liability,(h.start (h.inside hp).1).2]

end Knot

section
open Classical

noncomputable def reserve7 (s : Path) (N : Nat) : Int :=
  if s.Pinned N then s.levy N+3 else 0

theorem reserve_bound (s : Path) (N : Nat) :
    0≤s.reserve7 N ∧ s.reserve7 N≤s.levy N+3 := by
  have := s.levy_range N
  unfold reserve7
  split <;> omega

theorem Knot.stable (h : s.Knot i n) (m : Nat) :
    s.reserve7 (i+(n+2)+1+m)≤h.remain.reserve7 (i+1+m) := by
  by_cases hp : s.Pinned (i+(n+2)+1+m)
  · rw [reserve7,ite_eq_left hp,reserve7,ite_eq_left (h.pinned hp),h.pinned_levy hp]
    exact Int.le_refl _
  rw [reserve7,ite_eq_right hp]
  exact (h.remain.reserve_bound _).1

theorem reduce7 (s : Path) (N : Nat) :
    ∃ c : Path, ∃ m, c.Simple m ∧ Supported c m s N ∧
      s.energy7 N+s.reserve7 N≤2*c.turns m+3 := by
  induction N using Nat.strongRecOn generalizing s with
  | ind N ih =>
    rcases knot_or_simple s N with hs | ⟨i,n,k,rfl,h⟩
    · have := s.energy7_le N
      have := s.reserve_bound N
      exact ⟨s,N,hs,fun j hj => ⟨j,hj,rfl⟩,by omega⟩
    have hh := h.energy7_step k
    by_cases he : k=0
    · subst k
      rw [ite_eq_left rfl] at hh
      change s.energy7 (i+(n+2)+1+0)≤h.remain.energy7 (i+1)+3 at hh
      have hz : s.reserve7 (i+(n+2)+1+0)=0 :=
        ite_eq_right (fun p => Nat.lt_irrefl 0 (h.inside (m:=0) p).2)
      have := h.remain.energy7_le (i+1)
      have := h.remain.levy_range (i+1)
      exact ⟨h.remain,i+1,h.first_simple,h.covered 0,by omega⟩
    rw [ite_eq_right he] at hh
    obtain ⟨c,m,hs,hp,hhi⟩ := ih (i+1+k) (by omega) h.remain
    have := h.stable k
    exact ⟨c,m,hs,hp.chain (h.covered k),by omega⟩

theorem Clean.positive7 (h : s.Clean) {C : Int} (hc : (s.Pinned N ∧ C=0) ∨ C=6) :
    ∃ c : Path, ∃ m, c.Simple m ∧ Supported c m s N ∧
      2*s.clearGain N≤2*c.turns m+7*s.spent N+C := by
  obtain ⟨c,m,h₁,h₂,e⟩ := s.reduce7 N
  unfold energy7 at e
  have hf := s.cards_le N
  rw [h.zero N] at hf
  have hb : s.levy N+3≤s.reserve7 N+C := by
    rcases hc with ⟨hp,rfl⟩|rfl
    · rw [reserve7,ite_eq_left hp];omega
    have := s.levy_range N
    have := s.reserve_bound N
    omega
  unfold clearGain
  exact ⟨c,m,h₁,h₂,by omega⟩

theorem Clean.absolute7 (h : s.Clean) {C : Int} (hc : (s.Pinned N ∧ C=0) ∨ C=6) :
    ∃ c : Path, ∃ m, c.Simple m ∧ Supported c m s N ∧
      2*((s.clearGain N).natAbs:Int)≤2*((c.turns m).natAbs:Int)+7*s.spent N+C := by
  by_cases ht : 0≤s.clearGain N
  · obtain ⟨c,m,hs,hp,he⟩ := h.positive7 hc
    exact ⟨c,m,hs,hp,by omega⟩
  have hc' : (s.reflected.Pinned N ∧ C=0) ∨ C=6 := by
    rcases hc with h|h
    · exact .inl ⟨h.1.reflect,h.2⟩
    exact .inr h
  obtain ⟨c,m,hs,hp,he⟩ := h.reflect.positive7 hc'
  rw [s.clear_flip,s.spent_flip] at he
  refine ⟨c.reflected,m,c.reflect_simple hs,hp.unflip,?_⟩
  rw [c.opposite]
  omega

end
#print axioms Pinned.no_liability
#print axioms Knot.inside
#print axioms Knot.pinned
#print axioms Knot.pinned_levy
#print axioms reduce7
#print axioms Clean.absolute7
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path

/-!
# The discovery price at and above 7/9
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Seven
open Survey
variable {p q a V R B X : Nat}

theorem first_colors (s : State) (N : Nat) :
    let V := reach s N
    let R := N-V
    let D := 2*(2*(white s N:Int)-(V:Int)).natAbs-7*R-6
    D*D≤16*V+96 := by
  obtain ⟨c,m,hs,hp,hb⟩ := (Erased.clean s).absolute7 (N:=N) (C:=6) (.inr rfl)
  rw [Erased.repeat_count,Thirteen.exact_gain] at hb
  have hl := Erased.sublength hs hp
  have hs' := Compass.absolute c hs
  have ht : 2*(Stream.gain s N).natAbs-7*(N-reach s N)-6≤2*(c.turns m).natAbs := by
    have := size s N
    omega
  refine Nat.le_trans (Nat.mul_le_mul ht ht) ?_
  rw [Nat.mul_assoc 2 (c.turns m).natAbs,Nat.mul_left_comm (c.turns m).natAbs 2 _]
  omega

theorem square (hs : (2*V-4*B-7*R-6)*(2*V-4*B-7*R-6)≤16*V+96)
    (hc : 3*V≤5*R+8*B+17) :
    let Z := 2*V-4*B-7*R-6
    11*(Z*Z)+80*Z≤576*B+2480 := by
  let Z := 2*V-4*B-7*R-6
  change 11*(Z*Z)+80*Z≤576*B+2480
  change Z*Z≤16*V+96 at hs
  by_cases hh : Z=0
  · rw [hh];omega
  have ht : 2*V=4*B+7*R+6+Z := by unfold Z at *;omega
  omega

theorem active (s : State) (N B : Nat) (hb : reach s N≤white s N+B) :
    let V := reach s N
    let R := N-V
    let Z := 2*V-4*B-7*R-6
    11*(Z*Z)+80*Z≤576*B+2480 := by
  have hc := ceiling checked s N
  have h : 2*reach s N-4*B-7*(N-reach s N)-6≤
      2*(2*(white s N:Int)-(reach s N:Int)).natAbs-7*(N-reach s N)-6 := by omega
  exact square (Nat.le_trans (Nat.mul_le_mul h h) (first_colors s N)) (by omega)

def numerator (u : Nat) := 20736*(u*u)+7488*u+28880

def offset (u : Nat) := numerator u/6336

theorem absorb (u : Nat) (h : 11*(X*X)+80*X≤576*B+2480) :
    3168*(u*X)+19008*u≤6336*B+numerator u := by
  have hq : (11*X+40)*(11*X+40)≤6336*B+28880 := by
    rw [Nat.add_mul,Nat.mul_add (11*X),Nat.mul_assoc 11 X (11*X),
      Nat.mul_left_comm X 11 X,Nat.mul_comm (11*X) 40]
    omega
  have ht := Fare.product (144*u) (11*X+40)
  rw [Nat.mul_assoc 144 u (11*X+40),Nat.mul_add u (11*X),
    Nat.mul_left_comm u 11 X,Nat.mul_comm u 40,
    Nat.mul_assoc 144 u (144*u),Nat.mul_left_comm u 144 u] at ht
  unfold numerator
  omega

theorem endpoint (u : Nat)
    (h : 11*((2*V-4*B-7*R-6)*(2*V-4*B-7*R-6))+80*(2*V-4*B-7*R-6)≤576*B+2480) :
    6336*(u*V)≤3168*(7*u*R)+6336*((2*u+1)*B)+numerator u := by
  have ha := absorb (X:=2*V-4*B-7*R-6) u h
  have hh := Nat.mul_le_mul_left u (show 2*V≤4*B+7*R+6+(2*V-4*B-7*R-6) by omega)
  rw [Nat.mul_add,Nat.mul_add u (4*B+7*R),Nat.mul_add u (4*B),
    Nat.mul_left_comm u 4 B,Nat.mul_left_comm u 7 R,Nat.mul_comm u 6,Nat.mul_left_comm u 2 V] at hh
  rw [Nat.succ_mul (2*u) B,Nat.mul_assoc 7 u R,Nat.mul_assoc 2 u B]
  omega

theorem upper (hp : 7*(q-p)≤2*p) (ha : 2*(q-p)<a) :
    Fare.Active p q a (offset (q-p)) := by
  intro s N B hb
  let V := reach s N
  let R := N-V
  let u := q-p
  have he := endpoint (V:=V) (R:=R) (B:=B) u (active s N B hb)
  have hq := Nat.mul_le_mul_right V (show q≤p+u by unfold u;omega)
  have hr := Nat.mul_le_mul_right R (show 7*u≤2*p from hp)
  rw [Nat.mul_assoc 2 p R] at hr
  have hi := Nat.mul_le_mul_right B (show 2*u+1≤a from ha)
  have hn : p*N=p*V+p*R := by
    rw [←Nat.mul_add,show V+R=N by unfold R V;have := size s N;omega]
  rw [Nat.add_mul] at hq
  change q*V≤p*N+a*B+offset u
  unfold offset
  omega

theorem active_iff (hp : 7*q≤9*p) :
    (∃ C, Fare.Active p q a C) ↔ q≤p ∨ 2*(q-p)<a := by
  refine ⟨fun ⟨_,h⟩ => Fare.necessary h.finite,?_⟩
  rintro (h|h)
  · exact ⟨0,Fare.free h⟩
  exact ⟨_,upper (by omega) h⟩

theorem exists_iff (hp : 7*q≤9*p) :
    (∃ C, Spiral.Price p q a C) ↔ q≤p ∨ 2*(q-p)<a := by
  refine ⟨fun ⟨_,h⟩ => Fare.necessary h,?_⟩
  intro h
  obtain ⟨C,hc⟩ := (active_iff hp).mpr h
  exact ⟨C,hc.finite⟩

theorem boundary_iff (u a : Nat) :
    (∃ C, Spiral.Price (7*u) (9*u) a C) ↔ u=0 ∨ 4*u<a := by
  rw [exists_iff (by omega)]
  omega

#print axioms first_colors
#print axioms square
#print axioms active
#print axioms absorb
#print axioms endpoint
#print axioms upper
#print axioms active_iff
#print axioms exists_iff
#print axioms boundary_iff
end LangtonsAnt.Oblique.Clock.Snow.Winding.Seven
