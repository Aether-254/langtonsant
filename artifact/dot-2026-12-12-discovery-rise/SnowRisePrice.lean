import SnowRise

/-!
# Exact fixed-count prices above 7/11

The chosen time/count pair is optimal on a closed rational
interval. The strict interior has just one pair. At either end
the formula below tests equality on an actual measured pair.
It does not assert attainability of every arithmetic alternative
at the upper end.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Rise
open Survey

structure Window (B p q : Nat) : Prop where
  lo : 0<B
  hi : B≤16
  pos : 0<q
  left : 7*q≤11*p
  right : scale B*p≤top B*q

def price (B p q : Nat) := q*count B-p*time B

variable {B p q n V t m r s C : Nat}

private theorem mix (u v : Nat)
    (hl : 11*V+7*t≤7*n+11*m) (hr : s*V+r*t≤r*n+s*m) :
    (u*11+v*s)*V+(u*7+v*r)*t≤(u*7+v*r)*n+(u*11+v*s)*m ∧
    ((u*11+v*s)*V+(u*7+v*r)*t=(u*7+v*r)*n+(u*11+v*s)*m ↔
      (u=0 ∨ 11*V+7*t=7*n+11*m) ∧ (v=0 ∨ s*V+r*t=r*n+s*m)) := by
  have ha := Nat.mul_le_mul_left u hl
  have hb := Nat.mul_le_mul_left v hr
  simp only [Nat.mul_add] at ha hb
  simp only [Nat.add_mul,Nat.mul_assoc]
  refine ⟨by omega,?_⟩
  constructor
  · intro he
    constructor
    · by_cases h : u=0
      · exact .inl h
      right
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h)
      rw [Nat.mul_add,Nat.mul_add]
      omega
    · by_cases h : v=0
      · exact .inl h
      right
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h)
      rw [Nat.mul_add,Nat.mul_add]
      omega
  · rintro ⟨hu,hv⟩
    have h₁ : u*(11*V+7*t)=u*(7*n+11*m) := by
      rcases hu with h|h <;> simp [h]
    have h₂ : v*(s*V+r*t)=v*(r*n+s*m) := by
      rcases hv with h|h <;> simp [h]
    simp only [Nat.mul_add] at h₁ h₂
    omega

theorem blend (h : Window B p q) (f : FiniteState)
    (hd : f.black.Nodup) (hf : f.black.length=B) (n : Nat) :
    q*reach f.toState n+p*time B≤p*n+q*count B ∧
    (q*reach f.toState n+p*time B=p*n+q*count B ↔
      (scale B*p=top B*q ∨ 11*reach f.toState n+7*time B=7*n+11*count B) ∧
      (11*p=7*q ∨ scale B*reach f.toState n+top B*time B=top B*n+scale B*count B)) := by
  let u := top B*q-scale B*p
  let v := 11*p-7*q
  have hl := h.left
  have hr := h.right
  have hu : u=0 ↔ scale B*p=top B*q := by unfold u;omega
  have hv : v=0 ↔ 11*p=7*q := by unfold v;omega
  have hp : u*7+v*top B=p := by
    unfold u v top scale
    unfold top scale at hr
    by_cases hs : Short B <;> simp [hs] at hr ⊢ <;> omega
  have hq : u*11+v*scale B=q := by
    unfold u v top scale
    unfold top scale at hr
    by_cases hs : Short B <;> simp [hs] at hr ⊢ <;> omega
  obtain ⟨h₁,h₂⟩ := planes h.lo h.hi f hd hf n
  have hg := mix u v h₁ h₂
  rw [hp,hq,hu,hv] at hg
  exact hg

theorem value (h : Window B p q) : q*count B=p*time B+price B p q := by
  obtain ⟨f,hd,hf,_⟩ := sample h.lo h.hi
  have ha := (blend h f hd hf 0).1
  rw [Nat.mul_zero] at ha
  unfold price
  omega

theorem bound (h : Window B p q) (f : FiniteState)
    (hd : f.black.Nodup) (hf : f.black.length=B) (n : Nat) :
    q*reach f.toState n≤p*n+price B p q := by
  have := (blend h f hd hf n).1
  have := value h
  omega

theorem fixed (h : Window B p q) (C : Nat) :
    (∀ f : FiniteState, f.black.Nodup → f.black.length=B →
      ∀ n, q*reach f.toState n≤p*n+C) ↔ price B p q≤C := by
  constructor
  · intro hu
    obtain ⟨f,hd,hf,hv⟩ := sample h.lo h.hi
    have := hu f hd hf (time B)
    rw [hv,value h] at this
    omega
  · intro hc f hd hf n
    have := bound h f hd hf n
    omega

#print axioms blend
#print axioms value
#print axioms bound
#print axioms fixed
end LangtonsAnt.Oblique.Clock.Snow.Rise
