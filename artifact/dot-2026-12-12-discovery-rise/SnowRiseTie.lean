import SnowRisePrice

/-!
# Equality tests on the measured time-volume pair
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Rise
open Survey

variable {B p q n V : Nat}

def Earlier (B n V : Nat) : Prop :=
  if Short B then ∃ j, 0<j ∧ count B+j≤time B ∧ n+3*j=time B ∧ V+2*j=count B
  else n+14=time B ∧ V+9=count B

private theorem cap (d : Data B) (hm : V≤n)
    (hl : 11*V+7*time B≤7*n+11*count B) :
    scale B*V+top B*time B=top B*n+scale B*count B ↔
      (n=time B ∧ V=count B) ∨ Earlier B n V := by
  unfold scale top Earlier
  by_cases h : Short B
  · simp only [ite_eq_left h]
    constructor
    · intro he
      by_cases hn : n=time B
      · exact .inl ⟨hn,by omega⟩
      exact .inr ⟨time B+V-(n+count B),by omega,by omega,by omega,by omega⟩
    · rintro (⟨hn,hv⟩|⟨j,_,_,hn,hv⟩) <;> omega
  · simp only [ite_eq_right h]
    have := d.gap.2
    omega

private theorem corner
    (hl : 11*V+7*time B=7*n+11*count B)
    (hr : scale B*V+top B*time B=top B*n+scale B*count B) :
    n=time B ∧ V=count B := by
  unfold top scale at hr
  split at hr <;> omega

theorem ties (h : Window B p q) (f : FiniteState)
    (hd : f.black.Nodup) (hf : f.black.length=B) (n : Nat) :
    q*reach f.toState n=p*n+price B p q ↔
      (n=time B ∧ reach f.toState n=count B) ∨
      (11*p=7*q ∧ Face B n (reach f.toState n)) ∨
      (scale B*p=top B*q ∧ Earlier B n (reach f.toState n)) := by
  have hm := (gap f.toState 0 n).2
  simp only [Nat.zero_add,show reach f.toState 0=0 from rfl] at hm
  have hd' := data h.lo h.hi
  have hh := cap hd' hm (planes h.lo h.hi f hd hf n).1
  have hh' := face_iff h.lo h.hi f hd hf n
  have hx : 11*p=7*q → scale B*p≠top B*q := by
    have := h.pos
    unfold top scale
    split <;> omega
  have hv := value h
  have ht := (blend h f hd hf n).2
  constructor
  · intro he
    obtain ⟨hl,hr⟩ := ht.mp (by omega)
    rcases hr with hp|hr
    · exact .inr (.inl ⟨hp,hh'.mp (hl.resolve_left (hx hp))⟩)
    rcases hl with hq|hl
    · rcases hh.mp hr with ha|ha
      · exact .inl ha
      exact .inr (.inr ⟨hq,ha⟩)
    exact .inl (corner hl hr)
  · rintro (⟨hn,hw⟩|⟨hp,hf'⟩|⟨hq,he⟩)
    · rw [hw,hn]
      exact hv
    · have := ht.mpr ⟨.inr (hh'.mpr hf'),.inl hp⟩
      omega
    · have := ht.mpr ⟨.inl hq,.inr (hh.mpr (.inr he))⟩
      omega

theorem unique (h : Window B p q) (hl : 7*q<11*p) (hr : scale B*p<top B*q) :
    (∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      reach f.toState n=V ∧ q*reach f.toState n=p*n+price B p q) ↔
    n=time B ∧ V=count B := by
  constructor
  · rintro ⟨f,hd,hf,rfl,he⟩
    rcases (ties h f hd hf n).mp he with ha|⟨hp,_⟩|⟨hq,_⟩
    · exact ha
    · omega
    · omega
  · rintro ⟨rfl,rfl⟩
    obtain ⟨f,hd,hf,hv⟩ := sample h.lo h.hi
    exact ⟨f,hd,hf,hv,by rw [hv,value h]⟩

#print axioms ties
#print axioms unique
end LangtonsAnt.Oblique.Clock.Snow.Rise
