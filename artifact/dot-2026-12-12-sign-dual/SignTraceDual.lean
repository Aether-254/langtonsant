import SignPulseObserve

/-!
# A sharp label bound on one standard orbit

All candidate phases of the abstract experiment really occur on each
standard suffix. Even an arbitrary label depending on the entire state
or the absolute sampling time cannot improve the worst-case alphabet if
the observer receives only its value and the two delays.
-/

namespace LangtonsAnt.SignTrace.Pulse.Decode
open Delta (EndAt)

def Active (s : State) (t : Nat) := ∃ (p : Nat) (w : Point), 0<p ∧ HighwayFrom s t p w

def Sees (s : State) (t g x y : Nat) :=
  EndAt s t (t+x) ∧ EndAt s (t+g) (t+g+y)

def Resolves (s : State) (U g k : Nat) :=
  ∃ label : Nat → Nat, (∀ t, label t<k) ∧
    ∀ t u x y, Active s t → Active s u → Sees s t g x y → Sees s u g x y →
      label t=label u → phase U t=phase U u

variable {s : State} {U t g x y k : Nat} {v : Point}

theorem pair (hs : StandardHighwayFrom s U v) (ht : Active s t)
    (he : Sees s t g x y) : lag (phase U t)=x ∧ lag (phase U t+g)=y := by
  obtain ⟨p,w,hp,h⟩ := ht
  have h' : HighwayFrom s (t+g) p w := fun i hi => h i (by omega)
  have h₀ := Delta.unique he.1 (rewind hs h hp)
  have h₁ := Delta.unique he.2 (rewind hs h' hp)
  rw [←shifted_phase,mod_lag] at h₁
  omega

theorem realizes (hs : StandardHighwayFrom s U v) (i g : Nat) :
    Active s (U+i) ∧ Sees s (U+i) g (lag i) (lag (i+g)) := by
  refine ⟨⟨104,v,by decide,fun j hj => hs.1 j (by omega)⟩,time hs i,?_⟩
  rw [Nat.add_assoc U i g]
  exact time hs (i+g)

theorem experiment (hs : StandardHighwayFrom s U v) :
    Resolves s U g k ↔ ∃ label, Labels g k label := by
  constructor
  · rintro ⟨label,hk,hh⟩
    refine ⟨fun i => label (U+i),fun _ _ => hk _,?_⟩
    intro i j hi hj he hl
    obtain ⟨ht,ha⟩ := realizes hs i g
    obtain ⟨hu,hb⟩ := realizes hs j g
    rw [he.1,he.2] at ha
    have := hh _ _ _ _ ht hu ha hb hl
    unfold phase at this
    omega
  rintro ⟨label,hk,hh⟩
  refine ⟨fun t => label (phase U t), fun _ => hk _ (by unfold phase;omega),?_⟩
  intro t u x y ht hu ha hb hl
  obtain ⟨hx,hy⟩ := pair hs ht ha
  obtain ⟨hx',hy'⟩ := pair hs hu hb
  exact hh _ _ (by unfold phase;omega) (by unfold phase;omega)
    ⟨hx.trans hx'.symm,hy.trans hy'.symm⟩ hl

theorem symbols (hs : StandardHighwayFrom s U v) (g k : Nat) :
    Resolves s U g k ↔ cap g≤k :=
  (experiment hs).trans (alphabet _ _)

theorem fixed_width (hs : StandardHighwayFrom s U v) (g b : Nat) :
    Resolves s U g (2^b) ↔ bits g≤b :=
  (experiment hs).trans (binary _ _)

theorem unassisted (hs : StandardHighwayFrom s U v) (g : Nat) :
    Resolves s U g 1 ↔ ¬Bad (g%104) := by
  rw [symbols hs,cap]
  have hh : Triple (g%104) → Bad (g%104) := by unfold Triple Bad;omega
  by_cases hb : Bad (g%104)
  · simp only [ite_eq_left hb]
    split <;> simp [hb]
  have hn : ¬Triple (g%104) := fun h => hb (hh h)
  simp [hn,hb]

end LangtonsAnt.SignTrace.Pulse.Decode
