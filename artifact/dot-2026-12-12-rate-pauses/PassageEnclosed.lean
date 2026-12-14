import PassagePauses

/-!
# A geometric interpretation of a quiet block

During every silent block all head positions stay inside the closed
rectangle at its start. The sides include all initial ink by the input
hypothesis and may already be wider than the visited portion alone.
-/
namespace LangtonsAnt.FinitePassage.Span

theorem edges_mono (s : State) (a b : Int) {i j : Nat} (h : i≤j) :
    westEnd s a j≤westEnd s a i ∧ eastEnd s b i≤eastEnd s b j := by
  have hw := edge_mono (fun t => -(run s t).pos.1) (-a) h
  exact ⟨Int.neg_le_neg hw,edge_mono _ _ h⟩

theorem width_mono (s : State) (a b : Int) {i j : Nat} (h : i≤j) :
    width s a b i≤width s a b j := by
  have := edges_mono s a b h
  unfold width;omega

theorem fixed_width {s : State} {a b : Int} {T N : Nat} :
    width s a b (T+N)=width s a b T ↔
      ∀ j≤N, westEnd s a T≤(run s (T+j)).pos.1 ∧
        (run s (T+j)).pos.1≤eastEnd s b T := by
  constructor
  · intro he j hj
    have hh := head s a b T
    have hk := head s a b (T+j)
    have h0 := edges_mono s a b (show T≤T+j by omega)
    have h1 := edges_mono s a b (show T+j≤T+N by omega)
    unfold width at he
    omega
  · intro hb
    obtain ⟨i,hi,j,hj,he⟩ := width_window s a b T N
    have h0 := hb i hi
    have h1 := hb j hj
    omega

def Enclosed (s : State) (a b c d : Int) (T : Nat) (p : Point) : Prop :=
  (westEnd s a T≤p.1 ∧ p.1≤eastEnd s b T) ∧
  (westEnd (rotateState .east s) c T≤p.2 ∧ p.2≤eastEnd (rotateState .east s) d T)

theorem quiet_iff_enclosed {s : State} {a b c d : Int} {T N : Nat} :
    events s a b c d T N=[] ↔
      ∀ j≤N, Enclosed s a b c d T (run s (T+j)).pos := by
  have he := event_change s a b c d T N
  unfold extent heightSpan at he
  have hx := width_mono s a b (show T≤T+N by omega)
  have hy := width_mono (rotateState .east s) c d (show T≤T+N by omega)
  rw [←List.length_eq_zero_iff]
  constructor
  · intro hz j hj
    have h1 := fixed_width.mp (show width s a b (T+N)=width s a b T by omega) j hj
    have h2 := fixed_width.mp (show width (rotateState .east s) c d (T+N)=
      width (rotateState .east s) c d T by omega) j hj
    rw [rotate_run] at h2
    exact ⟨h1,h2⟩
  · intro hh
    have h1 := (fixed_width (s:=s) (a:=a) (b:=b) (T:=T) (N:=N)).mpr
      (fun j hj => (hh j hj).1)
    have h2 := (fixed_width (s:=rotateState .east s) (a:=c) (b:=d) (T:=T) (N:=N)).mpr
      (fun j hj => by rw [rotate_run];exact (hh j hj).2)
    omega

/-- Every finite-support run, including a run that already translates.
The same initial enclosing box works for every window. -/
theorem finite_enclosed_twenty {s : State} (hf : FiniteSupport s.board) :
    ∃ R : Nat, SeedBox s R ∧ ∀ T : Nat, ∃ j<616,
      ∀ i≤20, Enclosed s (-R) R (-R) R (T+20*j) (run s (T+20*j+i)).pos := by
  obtain ⟨R,h⟩ := seed_box hf
  refine ⟨R,h,fun T => ?_⟩
  obtain ⟨j,hj,he⟩ := quiet_twenty h.rectangle.ink T
  exact ⟨j,hj,quiet_iff_enclosed.mp he⟩

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.edges_mono
#print axioms LangtonsAnt.FinitePassage.Span.width_mono
#print axioms LangtonsAnt.FinitePassage.Span.fixed_width
#print axioms LangtonsAnt.FinitePassage.Span.quiet_iff_enclosed
#print axioms LangtonsAnt.FinitePassage.Span.finite_enclosed_twenty
