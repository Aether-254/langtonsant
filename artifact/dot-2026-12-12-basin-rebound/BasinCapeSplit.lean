import BasinCapeRecord

/-!
# A two-turn law suffices, even just at cofinal first failures

Both signed laws below remain hypotheses. The exact equivalence uses
the weaker cofinal condition, not the bounded-window test. It concerns
axial separations, not eventual translation of general trajectories.
-/
namespace LangtonsAnt.Basin.Cape
open Grid

def Rebound (q : Bool) : Prop :=
  ∀ {s : State} {X y : Int} {N : Nat}, Tight s → Single s q X y → Bounce s q X y →
    X+12≤(run s N).pos.1 → False

def NoRecords (q : Bool) : Prop :=
  ∀ {s : State}, FiniteSupport s.board → Tight s → Records s q → False

variable {s : State} {q : Bool}

theorem Barrier.rebound (h : Barrier q) : Rebound q :=
  fun ht he _ hu => h ht he hu

theorem Records.crossed (h : Records s q) (A D : Int) :
    ∃ X y N, A<X ∧ Single s q X y ∧ Bounce s q X y ∧ X+D≤(run s N).pos.1 := by
  obtain ⟨x,a,X,y,hx,hb,he,hu⟩ := h A
  obtain ⟨N,hN⟩ := h.east (X+D)
  exact ⟨X,y,N,Int.lt_of_le_of_lt hx hb.right,he,hu,hN⟩

theorem Rebound.no_records (b : Rebound q) : NoRecords q := by
  intro s _ ht h
  obtain ⟨_,_,_,_,he,hu,hN⟩ := h.crossed 0 12
  exact b ht he hu hN

theorem no_records_iff : (∀ q, NoRecords q) ↔ Universal 10 := by
  constructor
  · intro h
    have deny (s : State) (hf : FiniteSupport s.board) (ht : Tight s) : False := by
      obtain ⟨_,q,hf',ht',hr⟩ := ht.witness hf
      exact h q hf' ht' hr
    have l : Law := fun {s} hf _ ht => False.elim (deny s hf ht)
    exact (l.threshold 10).mpr (Nat.le_refl _)
  intro h q s hf ht _
  obtain ⟨i,j,_,_,_,_,hp⟩ := h s hf [] 0
  exact ht i j hp

theorem rebound_threshold (low : Rebound false) (high : Rebound true) (k : Nat) :
    Universal k ↔ k≤10 := by
  refine ⟨upper_bound,?_⟩
  have h : Universal 10 := no_records_iff.mp (by
    intro q
    cases q
    · exact low.no_records
    exact high.no_records)
  intro hk s hf F T
  obtain ⟨i,j,hi,hj,h₁,h₂,hp⟩ := h s hf F T
  refine ⟨i,j,hi,hj,h₁,h₂,?_⟩
  unfold Apart at hp ⊢
  omega

end LangtonsAnt.Basin.Cape
