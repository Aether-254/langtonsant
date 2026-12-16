import BasinFloodApproach

/-!
# Two-column predecessor costs

A crossing of the fresh cut has a westward crossing one height
below it. Using both heights, parity and the approach lemma gives
a signed drop of at most eight, even on a column of diameter nine.
When the twelve-column shelf has no nine-gap, the two signed cone
inputs instead yield a cost of two in one or two columns.
-/
namespace LangtonsAnt.Basin.Flood
open Grid Cone Cone.Shelf Cape.Channel

variable {s : State} {N t : Nat} {X z : Int} {q : Bool}

theorem launch_height (hs : s.pos.1<X) (hc : Clear s X)
    (he : X+12≤(run s N).pos.1) (hw : Wharf.Slim s N X 9)
    (ht : t≤N) (hf : Spray.First s X t)
    (hz : Sample s N q X z) (hn : ¬Sample s N q (X-1) z) :
    sign q (run s t).pos.2+(if q then 1 else 0)≤z+8 := by
  have h₀ : Wharf.Clear s N X := fun x _ hx _ _ => hc _ hx
  have h := Wharf.form hs (by omega : X+3≤(run s N).pos.1) hf ht h₀.fresh
  have hm : Hit s N X (sign q (sign q (run s t).pos.2+(if q then 1 else 0))) := by
    cases q
    · simpa [sign] using h.1.occupied.2
    simp [sign,show -(-(run s t).pos.2+1)=(run s t).pos.2-1 by omega]
    exact h.2.1.occupied.2
  by_cases hv : Sample s N q X (z-1)
  · have := hw.signed hv hm
    omega
  have hk := mark hz hs hc he hv hn
  have hi := first_entry hs hf
  have hp := east_parity hi.here hi.dir
  have := hw.signed hz hm
  cases q <;> simp [Mark,sign] at hk this ⊢ <;> omega

theorem drop (hs : s.pos.1<X-1) (hc : Clear s (X-1))
    (he : X+12≤(run s N).pos.1) (hw : Wharf.Slim s N X 9)
    (hz : Sample s N q X z) (hn : ¬Sample s N q (X-1) z) :
    ∃ a, Sample s N q (X-2) a ∧ a≤z+8 := by
  have hs₀ : s.pos.1<X := by omega
  obtain ⟨t,ht,hf⟩ := Spray.crossing hs₀ (by omega : X≤(run s N).pos.1)
  have hh := launch_height hs₀ (fun p hp => hc _ (by omega)) he hw ht hf hz hn
  obtain ⟨a,ha,hl,hu⟩ := pad hs hc hf ht
  exact ⟨sign q a,by rwa [Sample,sign_twice],by cases q <;> simp [sign] at hh ⊢ <;> omega⟩

theorem flat (hs : s.pos.1<X-1) (hc : Clear s (X-1))
    (he : X+12≤(run s N).pos.1) (tab : Closed 8 q)
    (hz : Sample s N q X z) (hn : ∀ a, Sample s N q (X-1) a → z+2≤a)
    (hg : ¬Shelf.Gap s N X) :
    Sample s N q (X-2) (z+2) ∧ Sample s N q (X-1) (z+2) := by
  have hc₀ : Clear s X := fun p hp => hc _ (by omega)
  have hs₀ : s.pos.1<X := by omega
  have hh (c) (h : Sample s N q X c) : Nearby s N q X c :=
    (alternative tab hs₀ hc₀ he h).resolve_right hg
  have hk := mark hz hs₀ hc₀ he (by
    intro hu
    obtain ⟨a,ha,hs⟩ := hh _ hu
    have := hn _ ha
    omega) (by intro h;have := hn _ h;omega)
  obtain ⟨a,ha,hs'⟩ := hh _ hz
  have := hn _ ha
  rw [show a=z+2 by omega] at ha
  refine ⟨?_,ha⟩
  apply Classical.byContradiction
  intro hu
  have hk' : Mark s q (X-1+1) z := by rwa [show X-1+1=X by omega]
  apply hk'.before.1
  apply mark ha hs hc (by omega) (by intro h;have := hn _ h;omega)
  rwa [show X-1-1=X-2 by omega]

end LangtonsAnt.Basin.Flood
