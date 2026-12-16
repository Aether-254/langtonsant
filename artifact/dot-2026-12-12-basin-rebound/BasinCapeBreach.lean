import BasinCapeMirror

/-!
# The first deficient diagonal rank

Fix a left-hand pose that violates the slope inequality with some
later *column*, not necessarily later in time. The least violating
column has a lowest occupied signed point. Its rank is beaten by
at least two in each intervening column: a gap of only one would
force an impossible checkerboard tag at an exposed lower corner.
Even rank two cannot occur at the left endpoint if the next column
also carries a low point. This saves the full endpoint allowance ten.
-/
namespace LangtonsAnt.Basin.Cape
open Grid Cone

structure Breach (s : State) (q : Bool) (x a X y : Int) : Prop where
  side : s.pos.1<x
  blank : Clear s x
  start : At s q x a
  right : x<X
  low : At s q X y
  least : ∀ b, At s q X b → y≤b
  fail : X+y+10<x+a
  prior : ∀ ⦃t z⦄, x≤t → t<X → At s q t z → x+a≤t+z+10

variable {s : State} {q : Bool} {A x a X y t z b : Int}

theorem breach (hs : s.pos.1<A) (hc : Clear s A) (ht : Thin s 9)
    (h : ¬Slope s q A) : ∃ x a X y, A≤x ∧ Breach s q x a X y := by
  simp only [Slope,Classical.not_forall,Int.not_le] at h
  obtain ⟨x,a,b,t,hx,hxt,ha,hb,hbad⟩ := h
  let P := fun n : Nat => ∃ z, At s q (x+n) z ∧ x+n+z+10<x+a
  have hh : P (t-x).toNat := by
    unfold P
    rw [show x+(t-x).toNat=t by omega]
    exact ⟨b,hb,hbad⟩
  obtain ⟨n,⟨z,hz,hz'⟩,hm⟩ := exists_first_nat P ⟨_,hh⟩
  obtain ⟨y,hy,hzy,hmin⟩ := ht.low (w:=9) hz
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

theorem Breach.charge (h : Breach s q x a X y) (ht : Thin s 9)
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

theorem Breach.extend (h : Breach s q x a X y) (ht : Thin s 9)
    (hl : x≤t) (hp : At s q t z) (hf : At s q (t+1) b)
    (hz : t+z≤X+y+2) (hb : t+1+b≤X+y+2) : x<t := by
  have := h.fail
  by_cases he : x=t
  · subst t
    have := ht.signed hp h.start
    have hm : Mark s q x a := by
      apply marked h.start h.side h.blank
      right
      exact ⟨fun hu => by have := ht.signed hp hu;omega,
        fun hu => by have := ht.signed hf hu;omega⟩
    have h₀ := h.origin
    cases q <;> simp [Mark,sign] at hm h₀ <;> omega
  omega

end LangtonsAnt.Basin.Cape
