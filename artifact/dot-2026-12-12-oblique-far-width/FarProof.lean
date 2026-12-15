import DelayProof
import FarView
import FarGuard

/-! # Coverage of the delayed scanner, including the opposite-wall seam -/
namespace LangtonsAnt.RankPorts.Far
open Packed

namespace Padded
variable {w : Word} {v : Window w} {s : Bool} {H : Nat} (u : Padded v s H)

private theorem caps {c : Delay.Cursor} {n : Nat} (hm : Delay.Models c.u (u.front c.d))
    (hz : v.charge s c.d + Delay.Window.floorCost n ≤ c.m) :
    (port false true (u.strip c.d)).length ≤ c.cap n ∧
    (port false false (u.strip c.d)).length ≤ c.cap n := by
  obtain ⟨hs,hl,_⟩ := hm.lengths
  have ha := u.strip_long c.d
  have hi := port_sum (u.strip c.d) true
  have ho := port_sum (u.strip c.d) false
  rw [← u.front_in] at hi
  rw [← u.front_out] at ho
  unfold Delay.Cursor.cap
  cases he : Window.horiz w.q c.d <;>
    simp only [he,Delay.Buffer.incoming,Delay.Buffer.outgoing,Bool.false_eq_true,↓reduceIte] at hi ho <;>
    omega

private theorem allowed {c : Delay.Cursor} {a : Lane} {ts : List Int} {n : Nat}
    (hm : Delay.Models c.u (u.front c.d))
    (ha : Delay.Placed ts (Delay.pair a (Delay.singleton c.u)) (Delay.pair (u.strip c.d) (u.front c.d)))
    (hw : c.d+n+3 < v.span)
    (hc : v.cost s (c.d+n+1) ≤ v.cost s c.d+c.m) (look : Nat) :
    c.amount a = v.charge s c.d ∧
    (Delay.Query.mk H s w.q look).allow n c a = true := by
  obtain ⟨_,hl,hb,ht⟩ := hm.lengths
  have hsize : a.length = (u.strip c.d).length := (ha.lanesEq false).size
  have hlong := u.strip_long c.d
  have hz : c.amount a = v.charge s c.d := by unfold Delay.Cursor.amount; omega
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
  simp only [Delay.Query.allow,hz,h₁,h₂,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨by omega,h₃⟩,?_⟩
  apply v.feasible_ok s look (c.d+1) n _ (by omega)
  rw [show c.d+1+n = c.d+n+1 by omega, v.cost_step s c.d]
  omega

theorem blocked {look : Nat} {c : Delay.Cursor} {n : Nat}
    (h : (Delay.Query.mk H s w.q look).verify n c = true)
    (hm : Delay.Models c.u (u.front c.d))
    (hsz : 36 ≤ v.span) (hd : c.d+n ≤ 18)
    (hw : c.d+n+2 < v.span)
    (hc : v.cost s (c.d+n) ≤ v.cost s c.d+c.m) : False := by
  induction n generalizing c with
  | zero => contradiction
  | succ n ih =>
    have hr := v.reserve s (c.d+1) n (by omega)
    rw [show c.d+1+n = c.d+(n+1) by omega,v.cost_step s c.d] at hr
    have hz : v.charge s c.d + Delay.Window.floorCost n ≤ c.m := by omega
    obtain ⟨hl,hg,hs⟩ := u.legal c.d hsz (by omega)
    obtain ⟨h₁,h₂⟩ := u.caps hm hz
    obtain ⟨a,ha,ts,hp⟩ := Delay.proposals hm (u.front_in c.d) (u.front_out c.d)
      hl hg hs (u.one_small c.d) (u.two_small c.d) h₁ h₂
    have hx : Model (times (Delay.pair (u.strip c.d) (u.front c.d))) (Delay.matrix c a) :=
      Bulk.close_ok hp.raw_ok
    obtain ⟨he,hy⟩ := u.allowed hm hp (by omega : c.d+n+3 < v.span) hc look
    have hn := Delay.Query.take h ha hy hx.consistent_eq
    apply ih hn
    · change Delay.Models _ (u.front (c.d+1))
      rw [u.front_step (by omega : c.d+3 < v.span)]
      exact hp.models hx u.cap s (Window.horiz w.q c.d)
    · change c.d+1+n ≤ 18
      omega
    · change c.d+1+n+2 < v.span
      omega
    · change v.cost s (c.d+1+n) ≤ v.cost s (c.d+1) + (c.m - c.amount a)
      rw [show c.d+1+n = c.d+(n+1) by omega,v.cost_step s c.d,he]
      omega

include u in
theorem lower {look n m : Nat}
    (h : (Delay.Query.mk H s w.q look).verify n (Delay.start m) = true)
    (hw : 36 ≤ v.span) (hd : n ≤ 18) : m < v.cost s n := by
  by_cases hc : m < v.cost s n
  · exact hc
  have hm : Delay.Models (Delay.start m).u (u.front (Delay.start m).d) := by
    rw [Delay.start]
    change Delay.Models Delay.empty (u.front 0)
    rw [u.front_zero]
    exact Delay.empty_models
  apply False.elim
  apply u.blocked h hm hw
  · simpa [Delay.start] using hd
  · simp [Delay.start]; omega
  · simp [Delay.start,Window.cost]
    omega

end Padded

theorem Window.narrow {w : Word} (v : Window w) {H lt lb mt mb : Nat}
    (heq : H = 134)
    (hl : w.P < 2*(mt+mb+2))
    (ht : (Delay.Query.mk H true w.q lt).verify 16 (Delay.start mt) = true)
    (hb : (Delay.Query.mk H false w.q lb).verify 18 (Delay.start mb) = true) :
    v.span ≤ 34 := by
  by_cases hw : v.span ≤ 34
  · exact hw
  have he := v.span_even
  obtain ⟨t⟩ := v.seam true heq (by omega)
  obtain ⟨b⟩ := v.seam false heq (by omega)
  have h₁ := t.lower ht (by omega) (by decide)
  have h₂ := b.lower hb (by omega) (by decide)
  have hj := v.joint true (by omega : 16+18+2 ≤ v.span)
  simp only [Bool.not_true] at hj
  omega

end LangtonsAnt.RankPorts.Far
