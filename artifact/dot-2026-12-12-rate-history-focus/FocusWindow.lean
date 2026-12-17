import FocusSharp

/-!
# Sharpness at every prescribed window offset
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus

def slide (w : Nat → Bool) (t i : Nat) := w (t+i)

variable {u v w : Nat → Bool} {s : State} {T : Nat} {v₀ : Point}

theorem slide_mem (hw : w ∈ atlas) (t : Nat) : slide w t ∈ atlas := by
  rcases in_catalogue.mp hw with rfl|⟨m,j,_,rfl⟩
  · exact in_catalogue.mpr (.inl rfl)
  apply in_catalogue.mpr
  refine .inr ⟨m,(j+t)%104,Nat.mod_lt _ (by decide),?_⟩
  have hc : Cycle (layer pulse m) 104 := by
    cases m
    · exact period
    · exact period.slice_period (by decide) _
    · exact period.slice_period (by decide) _
  funext i
  rw [slide,view,view,←Nat.add_assoc,←hc.reduce (j+t+i),
    ←hc.reduce ((j+t)%104+i)]
  congr 1
  omega

theorem undo (hw : w ∈ atlas) (t : Nat) : slide (slide w (103*t)) t=w := by
  funext i
  rw [slide,slide,show 103*t+(t+i)=104*t+i by omega,(cycle hw).lift]

theorem slide_inj (hu : u ∈ atlas) (hv : v ∈ atlas) (t : Nat)
    (h : slide u t=slide v t) : u=v := by
  funext i
  have he := congrFun h (103*t+i)
  rw [slide,slide,show t+(103*t+i)=104*t+i by omega,(cycle hu).lift,
    (cycle hv).lift] at he
  exact he

theorem window (t n : Nat) :
    (∀ u ∈ atlas, ∀ v ∈ atlas, Same (slide u t) (slide v t) n → u=v) ↔
      100≤n := by
  constructor
  · intro h
    apply (sharp n).mp
    intro u hu v hv he
    have hg := h _ (slide_mem hu (103*t)) _ (slide_mem hv (103*t))
    rw [undo hu t,undo hv t] at hg
    exact slide_inj hu hv _ (hg he)
  exact fun hn _ hu _ hv g =>
    slide_inj hu hv t (enough hn (slide_mem hu t) (slide_mem hv t) g)

theorem standard_window (h : StandardHighwayFrom s T v₀) (t n : Nat) :
    (∀ u v, Member s u → Member s v → Same (slide u t) (slide v t) n → u=v) ↔
      100≤n := by
  rw [←window t n]
  exact ⟨fun g u hu v hv => g u v ((standard h).mpr hu) ((standard h).mpr hv),
    fun g u v hu hv => g u ((standard h).mp hu) v ((standard h).mp hv)⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.slide_mem
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.undo
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.slide_inj
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.window
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.standard_window
