import FocusWindow

/-!
# Which local atlas factors force global atlas membership?
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality

open Wheel Wheel.Focus

/-- The target factor [b,b+n) occurs as a prefix of one atlas word.
The choice of infinite word may initially depend on b and n. -/
def Allowed (w : Nat → Bool) (b n : Nat) :=
  ∃ u ∈ atlas, ∀ i<n, w (b+i)=u i

def Local (w : Nat → Bool) (n : Nat) := ∀ b, Allowed w b n

variable {w u : Nat → Bool} {b c n m : Nat}

theorem of_mem (hw : w∈atlas) (n : Nat) : Local w n :=
  fun b => ⟨slide w b,slide_mem hw b,fun _ _ => rfl⟩

theorem Allowed.inside (h : Allowed w b n) (hb : b≤c) (he : c+m≤b+n) :
    Allowed w c m := by
  obtain ⟨u,hu,hg⟩ := h
  refine ⟨slide u (c-b),slide_mem hu _,fun i hi => ?_⟩
  rw [slide,←hg _ (by omega),show b+(c-b+i)=c+i by omega]

/-- A chosen 100-symbol decoding at b propagates through every
consecutive legal 101-symbol overlap. -/
theorem extend (hu : u∈atlas) (hm : ∀ i<100, w (b+i)=u i)
    (hl : ∀ j<n, Allowed w (b+j) 101) :
    ∀ i<n+100, w (b+i)=u i := by
  induction n with
  | zero => exact hm
  | succ n ih =>
    have he := ih (fun j hj => hl j (by omega))
    obtain ⟨v,hv,hg⟩ := hl n (by omega)
    have hs : v=slide u n := by
      apply at_hundred hv (slide_mem hu n)
      intro i hi
      rw [←hg _ (by omega),slide,Nat.add_assoc,he _ (by omega)]
    intro i hi
    by_cases hk : i<n+100
    · exact he _ hk
    rw [show i=n+100 by omega,←Nat.add_assoc,hg 100 (by decide),hs,slide]

theorem interval (hm : 101≤m) :
    Allowed w b m ↔ ∀ c≥b, c+101≤b+m → Allowed w c 101 := by
  constructor
  · exact fun h _ hc he => h.inside hc he
  intro h
  obtain ⟨u,hu,hx⟩ := h b (Nat.le_refl _) (by omega)
  have he := extend (w:=w) (b:=b) (n:=m-100) hu
    (fun i hi => hx i (by omega)) (fun j hj => h _ (by omega) (by omega))
  exact ⟨u,hu,fun i hi => he i (by omega)⟩

theorem local_iff (hn : 101≤n) : Local w n ↔ w∈atlas := by
  refine ⟨fun h => ?_,fun g => of_mem g _⟩
  obtain ⟨u,hu,hm⟩ := h 0
  have he : w=u := by
    funext i
    have hg := extend (w:=w) (b:=0) (n:=i) hu (fun j hj => hm _ (by omega))
      (fun j _ => (h (0+j)).inside (Nat.le_refl _) (by omega))
    simpa only [Nat.zero_add] using hg i (by omega)
  rwa [he]

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.of_mem
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.Allowed.inside
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.extend
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.interval
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.local_iff
