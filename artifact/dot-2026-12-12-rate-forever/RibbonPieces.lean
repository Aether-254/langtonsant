import RibbonErrors

/-!
# Five disjoint matches, with independently chosen phases

Every good 624-bit interval contains a 521-bit sample starting
at the next relative phase zero. The first four intervals pay for
the historical width at the fifth. Gaps are allowed between them.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

def Loaded (s : State) (a b c d : Int) (t q : Nat) : Prop :=
  (0<q → 4≤t) ∧ 12*q≤width s a b t ∧ 12*q≤width (rotateState .east s) c d t

def Pieces (s : State) (a b c d : Int) : Nat → Nat → Prop
  | 0,_ => True
  | n+1,t => ∃ u≥t, ∃ p, Perfect s a b c d u p 624 ∧ Pieces s a b c d n (u+624)

variable {s : State} {a b c d : Int} {t u p q n : Nat}

theorem Loaded.later (h : Loaded s a b c d t q) (hu : t≤u) : Loaded s a b c d u q :=
  ⟨fun hq => Nat.le_trans (h.1 hq) hu,Nat.le_trans h.2.1 (width_mono _ _ _ hu),
    Nat.le_trans h.2.2 (width_mono _ _ _ hu)⟩

theorem Loaded.ready (h : Loaded s a b c d t 4) : ReadyAt s a b c d t := by
  have he (z : Bool) : floorSize z≤12*4 := by cases z <;> decide
  exact ⟨h.1 (by decide),Nat.le_trans (he _) h.2.1,Nat.le_trans (he _) h.2.2⟩

theorem Perfect.loads (h : Perfect s a b c d t p 624) (hq : Loaded s a b c d t q) :
    Loaded s a b c d (t+624) (q+1) := by
  obtain ⟨_,h₁,h₂⟩ := hq
  have hh := Perfect.growth (n:=6) h
  rw [show 104*6=624 by decide] at hh
  unfold Loaded
  omega

theorem Perfect.sample (h : Perfect s a b c d t p 624) : Sample s a b c d (t+delay p) := by
  intro i hi
  obtain ⟨hl,he⟩ := delay_spec p
  rw [Nat.add_assoc,h _ (by omega),beat,beat]
  omega

theorem Perfect.extends_forever (h : Perfect s a b c d t p 624)
    (proof : Eight) (hs : InkRectangle s a b c d) (hl : Loaded s a b c d t 4) :
    ∀ i, record s a b c d (t+i)=true ↔ beat (p+i) := by
  intro i
  obtain ⟨hu,he⟩ := delay_spec p
  by_cases hi : i<624
  · exact h i hi
  have hr := (hl.later (u:=t+delay p) (by omega)).ready
  rw [show t+i=t+delay p+(i-delay p) by omega,h.sample.forever proof hs hr,beat,beat]
  omega

theorem Pieces.earlier (h : Pieces s a b c d n u) (hu : t≤u) : Pieces s a b c d n t := by
  cases n
  · trivial
  obtain ⟨r,hr,p,hp,hm⟩ := h
  exact ⟨r,Nat.le_trans hu hr,p,hp,hm⟩

theorem Pieces.loaded (h : Pieces s a b c d n t) (hl : Loaded s a b c d t q)
    (hn : 0<n) (he : n+q=5) :
    ∃ u≥t, ∃ p, Perfect s a b c d u p 624 ∧ Loaded s a b c d u 4 := by
  induction n generalizing t q with
  | zero => omega
  | succ n ih =>
    obtain ⟨r,hr,p,hp,hm⟩ := h
    by_cases hk : n=0
    · exact ⟨r,hr,p,hp,show Loaded s a b c d r 4 by rw [←show q=4 by omega];exact hl.later hr⟩
    obtain ⟨u,hu,j,hj,hq⟩ := ih hm (hp.loads (hl.later hr)) (by omega) (by omega)
    exact ⟨u,by omega,j,hj,hq⟩

theorem Pieces.fifth (h : Pieces s a b c d 5 t) (proof : Eight) (hs : InkRectangle s a b c d) :
    ∃ u≥t, ∃ p, (∀ i, record s a b c d (u+i)=true ↔ beat (p+i)) ∧
      ∃ v, DiagonalDrift v ∧ StandardHighwayFrom s (u+delay p+426) v := by
  obtain ⟨u,hu,p,hp,hq⟩ := h.loaded (q:=0) (by simp [Loaded]) (by decide) rfl
  exact ⟨u,hu,p,hp.extends_forever proof hs hq,
    hp.sample.standard proof hs (hq.later (Nat.le_add_right _ _)).ready⟩

theorem Pieces.highway (h : Pieces s a b c d 5 t) (proof : Eight) (hs : InkRectangle s a b c d) :
    ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  obtain ⟨_,_,_,_,hf⟩ := h.fifth proof hs
  exact ⟨_,hf⟩

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Perfect.loads
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Perfect.sample
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Perfect.extends_forever
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Pieces.loaded
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Pieces.fifth
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Pieces.highway
