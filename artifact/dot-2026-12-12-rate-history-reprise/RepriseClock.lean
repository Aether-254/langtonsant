import NoisyLatch

/-!
# Period propagation past the first late mark of each parity
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

/-- After a mark j at or after U, all equally phased departures i≥j
repeat at i+P. The phase tested here is parity, not residue modulo P. -/
structure Delay (w : Nat → Bool) (U P : Nat) : Prop where
  positive : 0<P
  pair : P%2=0
  after : ∀ j≥U, w j=true → ∀ i≥j, i%2=j%2 → w (i+P)=w i

variable {w : Nat → Bool} {s : State} {v : Point} {T P U i : Nat}

theorem delay (hh : HighwayFrom s T P v) (hp : 0<P) :
    ∃ U, ∀ w, Limit s w → Delay w U P := by
  obtain ⟨u,R,h⟩ := lock ⟨T,P,v,hp,hh⟩ (anchor s)
  obtain ⟨l,_,he,_⟩ := event_schedule hh (anchor s).a (anchor s).b
    (anchor s).c (anchor s).d
  have hc (t : Nat) (ht : l≤t) : bit s (anchor s) (t+P)=bit s (anchor s) t :=
    he t ht
  have hv := even hh
  refine ⟨max u l,fun w hw => ⟨hp,hv,?_⟩⟩
  intro j hj hm i hi hr
  obtain ⟨t,p,hg⟩ := hw (i+P+1)
  have hb : bit s p (t+j)=true := (hg j (by omega)).trans hm
  rw [←hg (i+P) (by omega),←hg i (by omega),←Nat.add_assoc,Bool.eq_iff_iff]
  constructor
  · intro hq
    by_cases hji : j=i
    · rw [←hji];exact hb
    have hk := anchor_mark hq
    rw [hc _ (by omega)] at hk
    exact Noisy.latched h (by omega) (by omega) (by omega) hb hk
  intro hq
  have hk := anchor_mark hq
  rw [←hc _ (by omega)] at hk
  exact Noisy.latched h (by omega) (by omega) (by omega) hb hk

theorem Delay.persist (h : Delay w U P) (hi : U≤i) (hb : w i=true) :
    w (i+P)=true := (h.after i hi hb i (Nat.le_refl _) rfl).trans hb

theorem Delay.persist_mul (h : Delay w U P) (hi : U≤i) (hb : w i=true) (k : Nat) :
    w (i+P*k)=true := by
  induction k with
  | zero => simpa using hb
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact h.persist (by omega) ih

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.delay
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Delay.persist
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Delay.persist_mul
