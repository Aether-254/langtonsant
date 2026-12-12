import DelayScan
import DelayView

/-! # Coverage of the delayed scanner, including the opposite-wall seam -/
namespace LangtonsAnt.RankPorts.Delay
open Packed

theorem Models.lengths {u : Buffer Slot} {f : Buffer Int}
    (h : Models u f) :
    u.short.length = f.short.length ∧ u.long.length = f.long.length ∧
    u.one.length = f.one.length ∧ u.two.length = f.two.length := by
  obtain ⟨ts,h⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · simpa using congrArg List.length h.short.exacts
  · simpa using congrArg List.length h.long.exacts
  · simpa using congrArg List.length h.one.exacts
  · simpa using congrArg List.length h.two.exacts

namespace Padded
variable {w : Word} {v : Window w} {s : Bool} {H : Nat} (u : Padded v s H)

private theorem caps {c : Cursor} {n : Nat} (hm : Models c.u (u.front c.d))
    (hz : v.charge s c.d + Window.floorCost n ≤ c.m) :
    (port false true (u.strip c.d)).length ≤ c.cap n ∧
    (port false false (u.strip c.d)).length ≤ c.cap n := by
  obtain ⟨hs,hl,_⟩ := hm.lengths
  have ha := u.strip_long c.d
  have hi := port_sum (u.strip c.d) true
  have ho := port_sum (u.strip c.d) false
  rw [← u.front_in] at hi
  rw [← u.front_out] at ho
  unfold Cursor.cap
  cases he : Window.horiz w.q c.d <;>
    simp only [he,Buffer.incoming,Buffer.outgoing,Bool.false_eq_true,↓reduceIte] at hi ho <;>
    omega

private theorem allowed {c : Cursor} {a : Lane} {ts : List Int} {n : Nat}
    (hm : Models c.u (u.front c.d))
    (ha : Placed ts (pair a (singleton c.u)) (pair (u.strip c.d) (u.front c.d)))
    (hw : c.d+n+3 < v.span)
    (hc : v.cost s (c.d+n+1) ≤ v.cost s c.d+c.m) (look : Nat) :
    c.amount a = v.charge s c.d ∧
    (Query.mk H s w.q look).allow n c a = true := by
  obtain ⟨_,hl,hb,ht⟩ := hm.lengths
  have hsize : a.length = (u.strip c.d).length := (ha.lanesEq false).size
  have hlong := u.strip_long c.d
  have hz : c.amount a = v.charge s c.d := by unfold Cursor.amount; omega
  have h₁ : c.u.one.length = v.long s (c.d+1) := by
    simpa only [Window.long,front,List.length_map,v.front_one] using hb
  have h₂ : c.u.two.length = v.long s (c.d+2) := by
    simpa only [Window.long,front,List.length_map,v.front_two] using ht
  have h₃ := v.live s (by omega : 0 < c.d+1) (by omega)
  rw [v.front_two] at h₃
  change 0 < v.long s (c.d+1) + v.charge s c.d at h₃
  have h₄ := v.cost_mono s (show c.d+1 ≤ c.d+n+1 by omega)
  rw [v.cost_step s c.d] at h₄
  refine ⟨hz,?_⟩
  simp only [Query.allow,hz,h₁,h₂,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨by omega,h₃⟩,?_⟩
  apply v.feasible_ok s look (c.d+1) n _ (by omega)
  rw [show c.d+1+n = c.d+n+1 by omega, v.cost_step s c.d]
  omega

theorem blocked {look : Nat} {c : Cursor} {n : Nat}
    (h : (Query.mk H s w.q look).verify n c = true)
    (hm : Models c.u (u.front c.d))
    (hw : c.d+n+2 < v.span)
    (hc : v.cost s (c.d+n) ≤ v.cost s c.d+c.m) : False := by
  induction n generalizing c with
  | zero => contradiction
  | succ n ih =>
    have hr := v.reserve s (c.d+1) n (by omega)
    rw [show c.d+1+n = c.d+(n+1) by omega,v.cost_step s c.d] at hr
    have hz : v.charge s c.d + Window.floorCost n ≤ c.m := by omega
    obtain ⟨hl,hg,hs⟩ := u.legal c.d
    obtain ⟨h₁,h₂⟩ := u.caps hm hz
    obtain ⟨a,ha,ts,hp⟩ := proposals hm (u.front_in c.d) (u.front_out c.d)
      hl hg hs (u.one_small c.d) (u.two_small c.d) h₁ h₂
    have hx : Model (times (pair (u.strip c.d) (u.front c.d))) (matrix c a) :=
      Bulk.close_ok hp.raw_ok
    obtain ⟨he,hy⟩ := u.allowed hm hp (by omega : c.d+n+3 < v.span) hc look
    have hn := Query.take h ha hy hx.consistent_eq
    apply ih hn
    · change Models _ (u.front (c.d+1))
      rw [u.front_step (by omega : c.d+3 < v.span)]
      exact hp.models hx u.cap s (Window.horiz w.q c.d)
    · change c.d+1+n+2 < v.span
      omega
    · change v.cost s (c.d+1+n) ≤ v.cost s (c.d+1) + (c.m - c.amount a)
      rw [show c.d+1+n = c.d+(n+1) by omega,v.cost_step s c.d,he]
      omega

include u in
theorem lower {look n m : Nat}
    (h : (Query.mk H s w.q look).verify n (start m) = true)
    (hw : n+2 < v.span) : m < v.cost s n := by
  by_cases hc : m < v.cost s n
  · exact hc
  have hm : Models (start m).u (u.front (start m).d) := by
    rw [start]
    change Models empty (u.front 0)
    rw [u.front_zero]
    exact empty_models
  apply False.elim
  apply u.blocked h hm
  · simpa [start] using hw
  · simp [start,Window.cost]
    omega

end Padded

theorem Window.narrow {w : Word} (v : Window w) {H lt lb mt mb : Nat}
    (hp : w.P ≤ H) (hc : H ≤ 138)
    (hl : H < 2*(mt+mb+2))
    (ht : (Query.mk H true w.q lt).verify 16 (start mt) = true)
    (hb : (Query.mk H false w.q lb).verify 16 (start mb) = true) :
    v.span ≤ 32 := by
  by_cases hw : v.span ≤ 32
  · exact hw
  have he := v.span_even
  obtain ⟨t⟩ := v.seam true hp hc
  obtain ⟨b⟩ := v.seam false hp hc
  have h₁ := t.lower ht (by omega)
  have h₂ := b.lower hb (by omega)
  have hj := v.joint true (by omega : 16+16+2 ≤ v.span)
  simp only [Bool.not_true] at hj
  omega

end LangtonsAnt.RankPorts.Delay
