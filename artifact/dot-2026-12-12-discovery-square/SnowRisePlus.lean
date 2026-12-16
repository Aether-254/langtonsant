import SnowSupport
import SnowRiseTie

/-!
# A larger interval at the earliest optimizer

The old endpoint alternatives with every queried site fresh are
subject to the opening-square restriction. This lets the certified
interval extend through 2/3 for all 1 ≤ B ≤ 15, and through 3/4 for
odd B ≤ 11. We continue to use the time, count and price functions
from Rise; no search for additional witnesses is required.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Square
open Survey

def Fine (B : Nat) : Prop := B≤11 ∧ B%2=1
instance (B : Nat) : Decidable (Fine B) := by unfold Fine;infer_instance

def top (B : Nat) := if Fine B then 3 else 2
def scale (B : Nat) := if Fine B then 4 else 3

structure Window (B p q : Nat) : Prop where
  lo : 0<B
  hi : B≤15
  pos : 0<q
  left : 7*q≤11*p
  right : scale B*p≤top B*q

def Earlier (B n V : Nat) : Prop :=
  if Fine B then n+4=Rise.time B ∧ V=n
  else ∃ j, 0<j ∧ Rise.count B+j≤Rise.time B ∧
    n+3*j=Rise.time B ∧ V+2*j=Rise.count B

variable {B p q n V C : Nat}

private theorem counts (hb : 0<B) (ht : B≤15) :
    Rise.time B≤Rise.count B+5 ∧
    (Fine B → Rise.time B=Rise.count B+1 ∧ 5*B+17≤2*Rise.time B) ∧
    (Rise.count B+3<Rise.time B → 5*B+39≤2*Rise.time B) := by
  unfold Rise.time Rise.count Rise.index Fine
  split <;> omega

theorem planes (hb : 0<B) (ht : B≤15) (f : FiniteState)
    (hd : f.black.Nodup) (hf : f.black.length=B) (n : Nat) :
    11*reach f.toState n+7*Rise.time B≤7*n+11*Rise.count B ∧
    scale B*reach f.toState n+top B*Rise.time B≤top B*n+scale B*Rise.count B := by
  have ht' : B≤16 := by omega
  have hl := (Rise.planes hb ht' f hd hf n).1
  have he : 11*reach f.toState n+7*Rise.time B=7*n+11*Rise.count B → Rise.time B≤n :=
    fun hh => (Rise.earliest hb ht' ((Rise.face_iff hb ht' f hd hf n).mp hh)).1
  have hm := (gap f.toState 0 n).2
  simp only [Nat.zero_add,show reach f.toState 0=0 from rfl] at hm
  have hc : reach f.toState n=n → 2*n≤5*B+10 := fun hv => hf ▸ marks f hv
  obtain ⟨ha,hb',hc'⟩ := counts hb ht
  refine ⟨hl,?_⟩
  unfold scale top
  by_cases h : Fine B
  · rw [ite_eq_left h,ite_eq_left h]
    have := hb' h
    omega
  · rw [ite_eq_right h,ite_eq_right h]
    omega

private theorem cap (hb : 0<B) (ht : B≤15) (hm : V≤n)
    (hl : 11*V+7*Rise.time B≤7*n+11*Rise.count B) :
    scale B*V+top B*Rise.time B=top B*n+scale B*Rise.count B ↔
      (n=Rise.time B ∧ V=Rise.count B) ∨ Earlier B n V := by
  unfold scale top Earlier
  by_cases h : Fine B
  · simp only [ite_eq_left h]
    have := ((counts hb ht).2.1 h).1
    omega
  · simp only [ite_eq_right h]
    constructor
    · intro he
      by_cases hn : n=Rise.time B
      · exact .inl ⟨hn,by omega⟩
      exact .inr ⟨Rise.time B+V-(n+Rise.count B),by omega,by omega,by omega,by omega⟩
    · rintro (⟨hn,hv⟩|⟨j,_,_,hn,hv⟩) <;> omega

theorem blend (h : Window B p q) (f : FiniteState)
    (hd : f.black.Nodup) (hf : f.black.length=B) (n : Nat) :
    q*reach f.toState n+p*Rise.time B≤p*n+q*Rise.count B ∧
    (q*reach f.toState n+p*Rise.time B=p*n+q*Rise.count B ↔
      n=Rise.time B ∧ reach f.toState n=Rise.count B ∨
      (7*q=11*p ∧ Rise.Face B n (reach f.toState n)) ∨
      (scale B*p=top B*q ∧ Earlier B n (reach f.toState n))) := by
  have hm := (gap f.toState 0 n).2
  simp only [Nat.zero_add,show reach f.toState 0=0 from rfl] at hm
  obtain ⟨hl,hr⟩ := planes h.lo h.hi f hd hf n
  have hg := sandwich (by decide : 0<11) (show 0<scale B by unfold scale;split <;> decide)
    h.pos h.left h.right hl hr
  have ht := h.hi
  rw [Rise.face_iff h.lo (by omega) f hd hf n,cap h.lo ht hm hl] at hg
  refine ⟨hg.1,hg.2.trans ?_⟩
  constructor
  · rintro (ha|hb|⟨ha,hc⟩)
    · exact .inl ha
    · exact .inr (.inl hb)
    rcases hc with hx|hx
    · exact .inl hx
    exact .inr (.inr ⟨ha,hx⟩)
  · rintro (ha|hb|⟨ha,hc⟩)
    · exact .inl ha
    · exact .inr (.inl hb)
    exact .inr (.inr ⟨ha,.inr hc⟩)

theorem value (h : Window B p q) : q*Rise.count B=p*Rise.time B+Rise.price B p q := by
  have ht := h.hi
  obtain ⟨f,hd,hf,_⟩ := Rise.sample h.lo (by omega)
  have := (blend h f hd hf 0).1
  rw [Nat.mul_zero] at this
  unfold Rise.price
  omega

theorem fixed (h : Window B p q) (C : Nat) :
    (∀ f : FiniteState, f.black.Nodup → f.black.length=B →
      ∀ n, q*reach f.toState n≤p*n+C) ↔ Rise.price B p q≤C := by
  constructor
  · intro hu
    have ht := h.hi
    obtain ⟨f,hd,hf,hv⟩ := Rise.sample h.lo (by omega)
    have := hu f hd hf (Rise.time B)
    rw [hv,value h] at this
    omega
  · intro hc f hd hf n
    have := (blend h f hd hf n).1
    have := value h
    omega

theorem ties (h : Window B p q) (f : FiniteState)
    (hd : f.black.Nodup) (hf : f.black.length=B) (n : Nat) :
    q*reach f.toState n=p*n+Rise.price B p q ↔
      (n=Rise.time B ∧ reach f.toState n=Rise.count B) ∨
      (7*q=11*p ∧ Rise.Face B n (reach f.toState n)) ∨
      (scale B*p=top B*q ∧ Earlier B n (reach f.toState n)) := by
  rw [←(blend h f hd hf n).2,value h]
  omega

theorem unique (h : Window B p q) (hl : 7*q<11*p) (hr : scale B*p<top B*q) :
    (∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      reach f.toState n=V ∧ q*reach f.toState n=p*n+Rise.price B p q) ↔
    n=Rise.time B ∧ V=Rise.count B := by
  constructor
  · rintro ⟨f,hd,hf,rfl,he⟩
    rcases (ties h f hd hf n).mp he with ha|⟨hp,_⟩|⟨hq,_⟩
    · exact ha
    · omega
    · omega
  · rintro ⟨rfl,rfl⟩
    have ht := h.hi
    obtain ⟨f,hd,hf,hv⟩ := Rise.sample h.lo (by omega)
    exact ⟨f,hd,hf,hv,by rw [hv,value h]⟩

theorem through_fifteen (hb : 0<B) (ht : B≤15) (hq : 0<q)
    (hl : 7*q≤11*p) (hr : 3*p≤2*q) : Window B p q := by
  refine ⟨hb,ht,hq,hl,?_⟩
  unfold scale top
  split <;> omega

theorem nine_fourteen (hb : 0<B) (ht : B≤15) :
    (∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      reach f.toState n=V ∧ 14*reach f.toState n=9*n+Rise.price B 9 14) ↔
    n=Rise.time B ∧ V=Rise.count B := by
  exact unique (through_fifteen (p:=9) (q:=14) hb ht (by decide) (by decide) (by decide)) (by decide)
    (by unfold scale top;split <;> decide)

theorem two_three (hf : Fine B) :
    (∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      reach f.toState n=V ∧ 3*reach f.toState n=2*n+Rise.price B 2 3) ↔
    n=Rise.time B ∧ V=Rise.count B := by
  have hb := hf.1
  have ho := hf.2
  exact unique (through_fifteen (B:=B) (p:=2) (q:=3) (by omega) (by omega) (by decide) (by decide) (by decide))
    (by decide) (by unfold scale top;rw [ite_eq_left hf,ite_eq_left hf];decide)

#print axioms planes
#print axioms blend
#print axioms value
#print axioms fixed
#print axioms ties
#print axioms unique
#print axioms through_fifteen
#print axioms nine_fourteen
#print axioms two_three
end LangtonsAnt.Oblique.Clock.Snow.Square
