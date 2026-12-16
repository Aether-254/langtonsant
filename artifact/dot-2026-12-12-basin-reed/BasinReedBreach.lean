import BasinReedAngle

/-!
# First failure with an allowance of thirteen

A cap of eleven leaves two full units of slack below thirteen.
This permits a strict left extension whenever any earlier signed
height has rank at most two above the first deficient rank.
No high-corner argument at the left endpoint is required.
-/
namespace LangtonsAnt.Basin.Reed
open Grid Cone

structure Breach (s : State) (q : Bool) (x a X y : Int) : Prop where
  side : s.pos.1<x
  blank : Clear s x
  start : At s q x a
  right : x<X
  low : At s q X y
  least : ∀ b, At s q X b → y≤b
  fail : X+y+13<x+a
  prior : ∀ ⦃t z⦄, x≤t → t<X → At s q t z → x+a≤t+z+13

variable {s : State} {q : Bool} {A x a X y t z b : Int}

theorem breach (hs : s.pos.1<A) (hc : Clear s A) (ht : Thin s 11)
    (h : ¬Angle s q A) : ∃ x a X y, A≤x ∧ Breach s q x a X y := by
  simp only [Angle,Classical.not_forall,Int.not_le] at h
  obtain ⟨x,a,b,t,hx,hxt,ha,hb,hbad⟩ := h
  let P := fun n : Nat => ∃ z, At s q (x+n) z ∧ x+n+z+13<x+a
  have hh : P (t-x).toNat := by
    unfold P
    rw [show x+(t-x).toNat=t by omega]
    exact ⟨b,hb,hbad⟩
  obtain ⟨n,⟨z,hz,hz'⟩,hm⟩ := exists_first_nat P ⟨_,hh⟩
  obtain ⟨y,hy,hzy,hmin⟩ := ht.low (w:=11) hz
  have hn : 0<n := by
    apply Nat.pos_of_ne_zero
    intro he
    subst n
    rw [show x+((0:Nat):Int)=x by omega] at hy
    have := ht.signed hy ha
    omega
  refine ⟨x,a,x+n,y,hx,by omega,fun p h => hc _ (by omega),ha,by omega,
    hy,hmin,by omega,?_⟩
  intro c d hl hr hp
  apply Int.le_of_not_gt
  intro hf
  apply hm (c-x).toNat (by omega)
  unfold P
  rw [show x+(c-x).toNat=c by omega]
  exact ⟨d,hp,hf⟩

theorem Breach.origin (h : Breach s q x a X y) : Mark s q X y := by
  have := h.side
  have := h.right
  have := h.fail
  apply marked h.low (by omega) (fun p hp => h.blank _ (by omega))
  left
  exact ⟨fun hp => by have := h.least _ hp;omega,
    fun hp => by have := h.prior (by omega) (by omega) hp;omega⟩

theorem Breach.charge (h : Breach s q x a X y) (ht : Thin s 11)
    (hl : x≤t) (hr : t<X) (hp : At s q t z) : X+y+2≤t+z := by
  have := h.side
  have := h.fail
  have := h.prior hl hr hp
  apply Int.le_of_not_gt
  intro hn
  have hx : x<t := by
    by_cases he : x=t
    · subst t;have := ht.signed hp h.start;omega
    omega
  have hm : Mark s q t z := by
    apply marked hp (by omega) (fun p hp => h.blank _ (by omega))
    left
    exact ⟨fun hu => by have := h.prior hl hr hu;omega,
      fun hu => by have := h.prior (by omega) (by omega) hu;omega⟩
  have h₀ := h.origin
  cases q <;> simp [Mark,sign] at hm h₀ <;> omega

theorem Breach.extend (h : Breach s q x a X y) (ht : Thin s 11)
    (hl : x≤t) (hp : At s q t z) (hz : t+z≤X+y+2) : x<t := by
  have := h.fail
  by_cases he : x=t
  · subst t;have := ht.signed hp h.start;omega
  omega

theorem Cap.relax {w : Nat} (h : Cap s w) (hw : w≤11) : Thin s 11 := by
  intro c z b hz hb
  have := h.thin hz hb
  omega

end LangtonsAnt.Basin.Reed
