import SnowRebateMass

/-!
# A six-vertex window within eleven columns

A nonzero index forces a visit to the viewpoint's column.
Choose min(6,L) consecutive vertices including one such visit;
slide the start left if necessary to stay in [0,L). This
requires neither a cyclic wrap nor any reused endpoint.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate
open Collar
variable {s c : Path} {q : Point} {i n : Nat}

theorem touch (h : c.Loop n) (he : index c q 0 (n+2)≠0) :
    ∃ j, j<n+2 ∧ (c.p j).1=q.1 := by
  apply Classical.byContradiction
  intro hx
  have miss (j : Nat) (hj : j≤n+2) : (c.p j).1≠q.1 := by
    by_cases ht : j=n+2
    · rw [ht,h.closes]
      exact fun h0 => hx ⟨0,by omega,h0⟩
    exact fun h0 => hx ⟨j,by omega,h0⟩
  have keep (j : Nat) (hj : j≤n+2) : (c.p j).1<q.1 ↔ (c.p 0).1<q.1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have ha := miss j (by omega)
      have hb := miss (j+1) hj
      have ht := ih (by omega)
      rw [c.walk] at hb ⊢
      cases hd : c.d j <;> simp only [hd,move] at hb ⊢ <;> omega
  by_cases h0 : (c.p 0).1<q.1
  · have ht := view c q .west (n+2) (fun j hj => (keep j hj).mpr h0)
    rw [h.closes,Int.sub_self] at ht
    exact he ht
  have ht := view c q .east (n+2) (fun j hj => by
    have := miss j hj
    have := keep j hj
    simp only [outside]
    omega)
  rw [h.closes,Int.sub_self] at ht
  exact he ht

theorem crossing (h : s.Knot i n)
    (ht : h.ring.turns (n+2)=4)
    (hb : 0<i → s.b i=false ∧ h.fix (s.b (i+(n+2)))=true) :
    ∃ j, j<n+2 ∧ (s.p (i+j)).1=(s.p 0).1 := by
  cases i with
  | zero => exact ⟨0,by omega,rfl⟩
  | succ i =>
    have hh := hb (by omega)
    exact touch h.closure (q:=s.p 0) (by rw [inner h ht hh.1 hh.2];decide)

theorem six (h : s.Knot i n)
    (ht : h.ring.turns (n+2)=4)
    (hb : 0<i → s.b i=false ∧ h.fix (s.b (i+(n+2)))=true)
    (r : Nat) (hr : n+2≤r) :
    let d := min 6 (n+2)
    ∃ l, l+d≤n+2 ∧
      (∀ k, l≤k → k<l+d → zone (s.p 0) 5 r (s.p (i+k))=true) ∧
      (∀ u v, l≤u → u<v → v<l+d → s.p (i+u)≠s.p (i+v)) := by
  obtain ⟨j,hj,hx⟩ := crossing h ht hb
  let d := min 6 (n+2)
  let l := min j (n+2-d)
  have hd : 1≤d ∧ d≤6 ∧ d≤n+2 := by unfold d;omega
  have hl : l≤j ∧ j<l+d ∧ l+d≤n+2 := by unfold l;omega
  refine ⟨l,hl.2.2,?_,fun u v _ hu hv => h.clear _ _ (by omega) (by omega)⟩
  intro k hk hk'
  change k<l+d at hk'
  have ha := close (h.ring.suffix l) (k:=j-l) (t:=k-l) (L:=5) (by omega) (by omega)
  change Near (s.p (i+(l+(j-l)))) (s.p (i+(l+(k-l)))) 5 at ha
  rw [Nat.add_sub_of_le hl.1,Nat.add_sub_of_le hk] at ha
  have hc := box h ht hb k (by omega)
  unfold Near at ha hc
  rw [zone,decide_eq_true_eq]
  omega

theorem six_charge (h : s.Knot i n) (m : Nat)
    (ht : h.ring.turns (n+2)=4)
    (hb : 0<i → s.b i=false ∧ h.fix (s.b (i+(n+2)))=true)
    (r : Nat) (hr : n+2≤r) :
    let a := zone (s.p 0) 5 r
    h.remain.spent (i+1+m) + mass a h.remain (i+1+m) + (min 6 (n+2) : Nat) ≤
      s.spent (i+(n+2)+1+m) + mass a s (i+(n+2)+1+m) := by
  obtain ⟨l,hl,hz,_⟩ := six h ht hb r hr
  exact local_charge h m _ hl hz

#print axioms touch
#print axioms crossing
#print axioms six
#print axioms six_charge
end LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate

/-!
# Exactly which nonterminal cuts need the window

The extra repeat at the first successor is needed only in
the equal-departure case. With opposite departures an eight
turn change forces both seam bits white. The ring itself then
starts with a black bit, so its length is at least six.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path
variable {s : Path} {i n : Nat}

theorem duplicate_entry {u v : Nat} (hp : s.p (u+1)=s.p (v+1))
    (hd : s.d (u+1)=s.d (v+1)) (hb : s.b (u+1)=s.b (v+1)) :
    s.p u=s.p v := by
  rw [s.bend,s.bend,hb] at hd
  have he : s.d u=s.d v := by
    cases hu : s.d u <;> cases hv : s.d v <;> cases hb' : s.b (v+1) <;>
      simp [hu,hv,hb',turn,Direction.right,Direction.left] at hd ⊢
  rw [s.walk,s.walk,he] at hp
  have hc (p q : Point) (d : Direction) (h : move p d=move q d) : p=q := by
    obtain ⟨x,y⟩ := p
    obtain ⟨a,b⟩ := q
    cases d <;> simp [move] at h ⊢ <;> omega
  exact hc _ _ _ hp

theorem Knot.shared (h : s.Knot i n) (hd : s.d i=s.d (i+(n+2)))
    (hb : s.b i=s.b (i+(n+2))) : i=0 := by
  cases i with
  | zero => rfl
  | succ k =>
    have hp := duplicate_entry (s:=s) (u:=k) (v:=k+1+(n+1)) h.again.symm hd hb
    exact (h.clear k _ (by omega) (by omega) hp).elim

theorem head_limit (c : Path) (n : Nat) :
    c.turns (n+1)≤weight (c.b 0)+(n:Int) := by
  unfold turns
  induction n with
  | zero => simp [total]
  | succ k ih =>
    have := weight_upper (c.b (k+1))
    rw [total]
    omega

namespace Knot
variable (h : s.Knot i n)

theorem eight_bits (ha : h.adjustment=4) :
    h.ring.b 0=true ∧ s.b (i+(n+2))=false := by
  change h.fix (s.b (i+(n+2)))=true ∧ _
  unfold adjustment fix swap at ha
  unfold fix swap
  by_cases hd : s.d i=s.d (i+(n+2))
  · rw [ite_eq_left hd,ite_eq_left hd] at ha
    omega
  rw [ite_eq_right hd,ite_eq_right hd] at ha
  rw [ite_eq_right hd]
  cases hi : s.b i <;> cases hj : s.b (i+(n+2)) <;> simp [hi,hj,weight] at ha ⊢

theorem shortfall (m : Nat)
    (hx : 1+h.extra m+(if m=0 then 1 else 0)+2*positive (s.b (i+(n+2))) < h.ring.turns (n+2)+h.adjustment) :
    h.ring.turns (n+2)=4 ∧
      (0<i → s.b i=false ∧ h.fix (s.b (i+(n+2)))=true) ∧
      h.ring.turns (n+2)+h.adjustment ≤ (min 6 (n+2) : Nat)+2*positive (s.b (i+(n+2))) := by
  have hp := positive_range (s.b (i+(n+2)))
  have hz : 0≤h.extra m := by unfold extra;split <;> omega
  have ha := h.seam_cases
  have ht : h.ring.turns (n+2)=4 := by have := h.closure.four;omega
  refine ⟨ht,?_,?_⟩
  · intro hi
    by_cases hd : s.d i=s.d (i+(n+2))
    · have hb : s.b i≠s.b (i+(n+2)) := fun he => Nat.ne_of_gt hi (h.shared hd he)
      have he : h.extra m+(if m=0 then 1 else 0)=1 := by
        by_cases hm : 0<m
        · rw [extra,ite_eq_left ⟨hd,hm⟩,ite_eq_right (by omega : m≠0)];rfl
        rw [extra,ite_eq_right (fun hu => hm hu.2),ite_eq_left (by omega : m=0)];rfl
      have hc : h.adjustment=0 := by
        unfold adjustment fix swap
        rw [ite_eq_left hd,ite_eq_left hd]
        omega
      have hj : s.b (i+(n+2))=true := by
        cases hw : s.b (i+(n+2)) with
        | false =>
          have hw' : positive (s.b (i+(n+2)))=1 := by rw [hw];rfl
          omega
        | true => rfl
      rw [hj] at hb
      rw [hj,fix,swap,ite_eq_left hd]
      have hw : s.b i=false := by
        cases hs : s.b i with
        | false => rfl
        | true => exact (hb hs).elim
      exact ⟨hw,rfl⟩
    have hb : s.b i=s.b (i+(n+2)) := by
      apply Classical.byContradiction
      intro hh
      exact Nat.ne_of_gt hi (h.first_only hd hh)
    have hj : s.b (i+(n+2))=false := by
      cases ht' : s.b (i+(n+2)) with
      | false => rfl
      | true =>
        have hh : h.adjustment= -4 := by simp [adjustment,fix,swap,hd,hb,ht',weight]
        omega
    exact ⟨hb.trans hj,by rw [fix,swap,ite_eq_right hd,hj];rfl⟩
  · have hh := head_limit h.ring (n+1)
    change h.ring.turns (n+2)≤ weight (h.ring.b 0)+((n+1:Nat):Int) at hh
    have hw := weight_upper (h.ring.b 0)
    by_cases he : h.adjustment=4
    · have hb := h.eight_bits he
      rw [hb.1] at hh
      change h.ring.turns (n+2)≤ -1+((n+1:Nat):Int) at hh
      have hp' : positive (s.b (i+(n+2)))=1 := by rw [hb.2];rfl
      omega
    omega

#print axioms shared
#print axioms eight_bits
#print axioms shortfall
end Knot
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path
