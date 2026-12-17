import SnowRebateBand

/-!
# Tightening the collar by the outgoing axis

Alternating axes give a telescoping half-step correction on
an open arc. On a closed ring the endpoint corrections cancel
on the two arcs between any two vertices, giving 4|Δy|≤L.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate
open Collar
variable {s c : Path} {q : Point} {i n : Nat}

theorem axis_budget (c : Path) {u v : Nat} (h : u≤v) :
    2*((c.p v).1-(c.p u).1) ≤ (v:Int)-u-axis (c.d u)+axis (c.d v) ∧
    2*((c.p u).1-(c.p v).1) ≤ (v:Int)-u-axis (c.d u)+axis (c.d v) ∧
    2*((c.p v).2-(c.p u).2) ≤ (v:Int)-u+axis (c.d u)-axis (c.d v) ∧
    2*((c.p u).2-(c.p v).2) ≤ (v:Int)-u+axis (c.d u)-axis (c.d v) := by
  induction v with
  | zero =>
    have hu : u=0 := by omega
    subst u;omega
  | succ v ih =>
    by_cases hu : u=v+1
    · subst u;omega
    have ha := ih (by omega)
    have hb := c.alternate v
    rw [c.walk]
    cases hd : c.d v <;> simp only [hd,axis,move] at ha hb ⊢ <;> omega

theorem local_x (c : Path) {u v : Nat} (ha : u≤v+5) (hb : v≤u+5) :
    (c.p u).1-3≤(c.p v).1 ∧ (c.p v).1≤(c.p u).1+3 := by
  have := axis_range (c.d u)
  have := axis_range (c.d v)
  rcases Nat.le_total u v with h|h
  · have := axis_budget c h;omega
  have := axis_budget c h;omega

theorem ring_y (h : c.Loop n) {u v : Nat} (hu : u≤n+2) (hv : v≤n+2) :
    4*((c.p u).2-(c.p v).2)≤(n:Int)+2 := by
  have he : axis (c.d (n+2))=axis (c.d 0) := by
    have ha := c.alternate (n+1)
    change axis (c.d (n+2))+axis (c.d (n+1))=1 at ha
    have hb := axis_turn (c.d (n+1)) (c.b 0)
    rw [←h.turns] at hb
    omega
  have forward (a b : Nat) (ha : a≤b) (hb : b≤n+2) :
      4*((c.p a).2-(c.p b).2)≤(n:Int)+2 ∧
      4*((c.p b).2-(c.p a).2)≤(n:Int)+2 := by
    have h₀ := axis_budget c (Nat.zero_le a)
    have h₁ := axis_budget c ha
    have h₂ := axis_budget c hb
    rw [he,h.closes] at h₂
    omega
  rcases Nat.le_total u v with hh|hh
  · exact (forward u v hh hv).1
  exact (forward v u hh hu).2

theorem shield (h : c.Loop n) (he : index c q 0 (n+2)≠0)
    (r : Nat) (hr : n+2<4*r) (k : Nat) (hk : k<n+2) :
    q.2-r≤(c.p k).2 ∧ (c.p k).2≤q.2+r := by
  constructor
  · apply Int.le_of_not_gt
    intro hx
    have ht := view c q .south (n+2) (fun j hj => by
      have := ring_y h hj (Nat.le_of_lt hk)
      simp only [outside]
      omega)
    rw [h.closes,Int.sub_self] at ht
    exact he ht
  apply Int.le_of_not_gt
  intro hx
  have ht := view c q .north (n+2) (fun j hj => by
    have := ring_y h (Nat.le_of_lt hk) hj
    simp only [outside]
    omega)
  rw [h.closes,Int.sub_self] at ht
  exact he ht

theorem window (h : s.Knot i n)
    (ht : h.ring.turns (n+2)=4)
    (hb : 0<i → s.b i=false ∧ h.fix (s.b (i+(n+2)))=true)
    (r : Nat) (hr : n+2<4*r) :
    let d := min 6 (n+2)
    ∃ l, l+d≤n+2 ∧
      (∀ k, l≤k → k<l+d → zone (s.p 0) 3 r (s.p (i+k))=true) ∧
      (∀ u v, l≤u → u<v → v<l+d → s.p (i+u)≠s.p (i+v)) := by
  obtain ⟨j,hj,hx⟩ := crossing h ht hb
  let d := min 6 (n+2)
  let l := min j (n+2-d)
  have hd : 1≤d ∧ d≤6 ∧ d≤n+2 := by unfold d;omega
  have hl : l≤j ∧ j<l+d ∧ l+d≤n+2 := by unfold l;omega
  refine ⟨l,hl.2.2,?_,fun u v _ hu hv => h.clear _ _ (by omega) (by omega)⟩
  intro k hk hk'
  change k<l+d at hk'
  have ha := local_x s (u:=i+j) (v:=i+k) (by omega) (by omega)
  have hy : (s.p 0).2-r≤(s.p (i+k)).2 ∧ (s.p (i+k)).2≤(s.p 0).2+r := by
    change (s.p 0).2-r≤(h.ring.p k).2 ∧ (h.ring.p k).2≤(s.p 0).2+r
    cases i with
    | zero =>
      change (h.ring.p 0).2-r≤(h.ring.p k).2 ∧ (h.ring.p k).2≤(h.ring.p 0).2+r
      have hy₀ := ring_y h.closure (u:=0) (v:=k) (by omega) (by omega)
      have hy₁ := ring_y h.closure (u:=k) (v:=0) (by omega) (by omega)
      omega
    | succ i =>
      have hp := hb (by omega)
      exact shield h.closure (by rw [inner h ht hp.1 hp.2];decide) r hr k (by omega)
  rw [zone,decide_eq_true_eq]
  omega

#print axioms axis_budget
#print axioms local_x
#print axioms ring_y
#print axioms shield
#print axioms window
end LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate

/-!
# A signed account for short and long cuts

The discount is restricted to first visits in the seven-column
window. A nonterminal short cut never raises this account. A
terminal cut may cost one unit once; a long cut costs at most five
units and removes at least 4r query times.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate
open Path
variable {s : Path} {i n : Nat}

noncomputable def net (s : Path) (N r : Nat) : Int :=
  s.clearGain N - 2*s.spent N - mass (zone (s.p 0) 3 r) s N

theorem net_le (s : Path) (N r : Nat) : net s N r≤s.turns N := by
  have := s.spent_nonneg N
  have := s.twiceSum_nonneg N
  have := mass_ge (zone (s.p 0) 3 r) s N
  unfold net clearGain
  omega

theorem worst (h : s.Knot i n) :
    h.ring.turns (n+2)+h.adjustment≤1+2*positive (s.b (i+(n+2)))+5 := by
  have := h.closure.four
  have := h.seam_cases
  have := positive_range (s.b (i+(n+2)))
  by_cases ha : h.adjustment=4
  · have hp : positive (s.b (i+(n+2)))=1 := by rw [(h.eight_bits ha).2];rfl
    omega
  omega

theorem debit (h : s.Knot i n) (m r : Nat) :
    net s (i+(n+2)+1+m) r≤net h.remain (i+1+m) r+(if m=0 then 1 else 0) ∨
    (4*r≤n+2 ∧ net s (i+(n+2)+1+m) r≤net h.remain (i+1+m) r+5) := by
  have hs := h.seams m
  have hp := h.pay m
  have he : 0≤h.extra m := by unfold Knot.extra;split <;> omega
  have hq := h.positives m
  have hb := mono (zone (s.p 0) 3 r) (c:=h.remain) (s:=s)
    (m:=i+1+m) (N:=i+(n+2)+1+m) (h.covered m)
  unfold net clearGain
  rw [h.before_pos (Nat.zero_le i)]
  by_cases hr : n+2<4*r
  · left
    by_cases hx : 1+h.extra m+(if m=0 then 1 else 0)+2*positive (s.b (i+(n+2))) <
        h.ring.turns (n+2)+h.adjustment
    · obtain ⟨ht,hc,hv⟩ := h.shortfall m hx
      obtain ⟨l,hl,hz,_⟩ := window h ht hc r hr
      have hu := local_charge h m (zone (s.p 0) 3 r) hl hz
      split <;> omega
    omega
  have := worst h
  right
  omega

theorem spread {A B δ : Int} {r n : Nat} (hd : 0≤δ)
    (h : A≤B+δ ∨ (4*r≤n+2 ∧ A≤B+5)) :
    4*(r:Int)*A ≤ 4*(r:Int)*(B+δ)+5*((n:Int)+2) := by
  have hr : 0≤4*(r:Int) := by omega
  rcases h with h|⟨hl,h⟩
  · have := Int.mul_le_mul_of_nonneg_left h hr
    omega
  have hh := Int.mul_le_mul_of_nonneg_left (show A≤B+δ+5 by omega) hr
  rw [Int.mul_add (4*(r:Int)) (B+δ) 5,Int.mul_comm _ 5] at hh
  omega

theorem reduce (s : Path) (N r : Nat) :
    ∃ c : Path, ∃ u, c.Simple u ∧ c.Supported u s N ∧
      4*(r:Int)*net s N r ≤ 4*(r:Int)*(c.turns u + 1)+5*(N:Int) := by
  induction N using Nat.strongRecOn generalizing s with
  | ind N ih =>
    have hr : 0≤4*(r:Int) := by omega
    rcases knot_or_simple s N with hs|⟨i,n,m,rfl,h⟩
    · refine ⟨s,N,hs,fun j hj => ⟨j,hj,rfl⟩,?_⟩
      have := Int.mul_le_mul_of_nonneg_left (net_le s N r) hr
      rw [Int.mul_add,Int.mul_one];omega
    have ht := spread (r:=r) (n:=n) (δ:=if m=0 then 1 else 0)
      (by split <;> omega) (debit h m r)
    by_cases hm : m=0
    · subst m
      refine ⟨h.remain,i+1,h.first_simple,h.covered 0,?_⟩
      have := Int.mul_le_mul_of_nonneg_left (net_le h.remain (i+1) r) hr
      rw [ite_eq_left rfl] at ht
      simp only [Nat.add_zero] at ht ⊢
      rw [Int.mul_add,Int.mul_one] at ht
      rw [Int.mul_add,Int.mul_one];omega
    obtain ⟨c,u,hc,hp,hu⟩ := ih (i+1+m) (by omega) h.remain
    refine ⟨c,u,hc,hp.chain (h.covered m),?_⟩
    rw [ite_eq_right hm,Int.add_zero] at ht
    omega

#print axioms net_le
#print axioms worst
#print axioms debit
#print axioms reduce
end LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate

/-!
# A square-root-scale remainder for first visits

The radius r is arbitrary. The positive and reflected cuts need
not retain the same simple path. The support implication is
needed only to bound the final length by the number of sites.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate
open Survey

def surcharge (r : Nat) : Nat := 14*r+8

theorem upper (s : Path) (N r : Nat) :
    ∃ c : Path, ∃ m, c.Simple m ∧ c.Supported m s N ∧
      4*(r:Int)*s.clearGain N ≤ 4*(r:Int)*(c.turns m+2*s.spent N+surcharge r)+5*N := by
  obtain ⟨c,m,hc,hp,ht⟩ := reduce s N r
  refine ⟨c,m,hc,hp,?_⟩
  let w := 2*s.spent N+(surcharge r:Int)-1
  have he : s.clearGain N≤net s N r+w := by
    have hv := capacity s N (s.p 0) 3 r
    change mass (zone (s.p 0) 3 r) s N ≤ ((7*(2*r+1):Nat):Int) at hv
    unfold w net surcharge
    omega
  have hx : c.turns m+2*s.spent N+(surcharge r:Int)=c.turns m+1+w := by unfold w;omega
  have hh := Int.mul_le_mul_of_nonneg_left he (show 0≤4*(r:Int) by omega)
  rw [Int.mul_add] at hh
  rw [hx,Int.mul_add (4*(r:Int)) (c.turns m+1) w]
  omega

theorem both (s : Path) (N r : Nat) :
    ∃ c : Path, ∃ m, c.Simple m ∧ c.Supported m s N ∧
      4*(r:Int)*(s.clearGain N).natAbs ≤
        4*(r:Int)*(((c.turns m).natAbs:Int)+2*s.spent N+surcharge r)+5*N := by
  have hr : 0≤4*(r:Int) := by omega
  by_cases he : 0≤s.clearGain N
  · obtain ⟨c,m,hc,hp,ht⟩ := upper s N r
    refine ⟨c,m,hc,hp,?_⟩
    rw [show ((s.clearGain N).natAbs:Int)=s.clearGain N by omega]
    have hh := Int.mul_le_mul_of_nonneg_left
      (show c.turns m+2*s.spent N+(surcharge r:Int) ≤
        ((c.turns m).natAbs:Int)+2*s.spent N+surcharge r by omega) hr
    omega
  obtain ⟨c,m,hc,hp,ht⟩ := upper s.reflected N r
  refine ⟨c.reflected,m,c.reflect_simple hc,hp.unflip,?_⟩
  rw [s.clear_flip,s.spent_flip] at ht
  rw [show ((s.clearGain N).natAbs:Int)= -s.clearGain N by omega,c.opposite]
  have hh := Int.mul_le_mul_of_nonneg_left
    (show c.turns m+2*s.spent N+(surcharge r:Int) ≤
      ((-c.turns m).natAbs:Int)+2*s.spent N+surcharge r by omega) hr
  omega

theorem first_colors (s : State) (N r : Nat) :
    let V := reach s N
    let R := N-V
    let D := (2*(white s N:Int)-(V:Int)).natAbs
    ∃ X : Nat, X*X≤4*V+24 ∧ 4*r*D≤4*r*(X+2*R+surcharge r)+5*N := by
  obtain ⟨c,m,hs,hp,hb⟩ := both (orbit s) N r
  have hl := Erased.sublength hs hp
  have ht := Compass.absolute c hs
  refine ⟨(c.turns m).natAbs,by omega,?_⟩
  have hr : (N:Int)-(reach s N:Int)=((N-reach s N:Nat):Int) := by have := size s N;omega
  rw [Erased.repeat_count,Thirteen.exact_gain,hr] at hb
  apply Int.ofNat_le.mp
  simp only [Int.natCast_mul,Int.natCast_add]
  exact hb

#print axioms upper
#print axioms both
#print axioms first_colors
end LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate
