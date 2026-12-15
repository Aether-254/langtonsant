import RipplePeriod

/-! # The exact price in least periods of observing a single bit -/
namespace LangtonsAnt.Ripple
variable {f : Nat → Bool} {s : State} {T P Q : Nat} {v : Point}

def Eventual (f : Nat → Bool) (P : Nat) := ∃ T, Periodic f T P

def Least (f : Nat → Bool) (P : Nat) :=
  0<P ∧ Eventual f P ∧ ∀ Q, 0<Q → Eventual f Q → P≤Q

theorem Periodic.later (h : Periodic f T P) {U : Nat} (hu : T≤U) :
    Periodic f U P := fun n hn => h n (Nat.le_trans hu hn)

theorem Eventual.sub (hq : Eventual f Q) (hp : Eventual f P) (hle : P≤Q) :
    Eventual f (Q-P) := by
  obtain ⟨t,hq⟩ := hq
  obtain ⟨u,hp⟩ := hp
  refine ⟨t+u,?_⟩
  intro n hn
  rw [← hp (n+(Q-P)) (by omega),show n+(Q-P)+P=n+Q by omega,hq n (by omega)]

theorem Eventual.to_reads (h : Eventual (signal s) P) : Eventual (readColor s) P := by
  obtain ⟨T,h⟩ := h
  exact ⟨T+1,reads h⟩

theorem Eventual.double (h : Eventual (readColor s) P) : Eventual (signal s) (2*P) := by
  obtain ⟨T,h⟩ := h
  obtain ⟨v,hv⟩ := highwayFrom_iff_reads.mpr (h.later (U:=T+1) (by omega))
  exact ⟨T,twice hv⟩

theorem eventual_iff (s : State) :
    (∃ P, 0<P ∧ Eventual (signal s) P) ↔
    ∃ P, 0<P ∧ Eventual (readColor s) P := by
  constructor
  · rintro ⟨P,hp,h⟩; exact ⟨P,hp,h.to_reads⟩
  · rintro ⟨P,hp,h⟩; exact ⟨2*P,by omega,h.double⟩

theorem exact_price (h : HighwayFrom s T P v) :
    Eventual (signal s) P ↔ Preserves v := by
  constructor
  · rintro ⟨U,hU⟩
    have hv : HighwayFrom s (T+U+1) P v := fun n hn => h n (by omega)
    exact (preserves_iff hv).mp (hU.later (by omega))
  · intro hs
    have hv : HighwayFrom s (T+1) P v := fun n hn => h n (by omega)
    exact ⟨T,(preserves_iff hv).mpr hs⟩

theorem same (hp : Least (readColor s) P) (h : HighwayFrom s T P v)
    (hv : Preserves v) : Least (signal s) P :=
  ⟨hp.1,(exact_price h).mpr hv,fun _ hq h' => hp.2.2 _ hq h'.to_reads⟩

theorem doubled (hp : Least (readColor s) P) (h : HighwayFrom s T P v)
    (hv : ¬Preserves v) : Least (signal s) (2*P) := by
  refine ⟨by have := hp.1;omega,hp.2.1.double,?_⟩
  intro Q hq h'
  have hg := h'.to_reads
  have he := hp.2.2 _ hq hg
  by_cases hn : Q=P
  · subst Q
    exact (hv ((exact_price h).mp h')).elim
  · have := hp.2.2 (Q-P) (by omega) (hg.sub hp.2.1 he)
    omega

theorem least_iff (hp : Least (readColor s) P) (h : HighwayFrom s T P v) :
    Least (signal s) Q ↔ (Q=P ∧ Preserves v) ∨ (Q=2*P ∧ ¬Preserves v) := by
  constructor
  · intro hq
    by_cases hv : Preserves v
    · have hm := same hp h hv
      exact .inl ⟨Nat.le_antisymm (hq.2.2 _ hm.1 hm.2.1) (hm.2.2 _ hq.1 hq.2.1),hv⟩
    · have hm := doubled hp h hv
      exact .inr ⟨Nat.le_antisymm (hq.2.2 _ hm.1 hm.2.1) (hm.2.2 _ hq.1 hq.2.1),hv⟩
  · rintro (⟨rfl,hv⟩|⟨rfl,hv⟩)
    · exact same hp h hv
    · exact doubled hp h hv

end LangtonsAnt.Ripple
