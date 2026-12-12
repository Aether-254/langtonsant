import TenSeed
import TenClosure
import BP163TightStrip
import DiagonalStripPeriodicity

/-!
A finite frontier certificate with successful west returns and no time-outs
suffices to classify all finite-support tails in an eventual span-ten strip.
Here and below this is conditional on the explicitly displayed certificate.
-/
namespace LangtonsAnt.WidthTen

open DiagonalStrip

theorem launch_mem {B X : Int} {s : State}
    (hw : s.pos.1 < X) (he : X ≤ (step s).pos.1)
    (hlo : B ≤ weight s.pos) (hhi : weight (step s).pos ≤ B+10)
    (ha : (B+1)%2 = axisParity s) :
    (step s).pos.1 = X ∧ (step s).dir = .east ∧ weight (step s).pos-B ∈ launches := by
  have h := eastEntry_positions (cut := X-1) (s := s) (t := 0)
    ⟨show s.pos.1 ≤ X-1 by omega, show X-1 < (step s).pos.1 by omega⟩
  have hu : (step s).pos.1 = X-1+1 := h.2.1
  have hd : (step s).dir = .east := h.2.2
  refine ⟨by omega,hd,?_⟩
  have hweight : weight (step s).pos = weight s.pos+1 := by
    change weight (move s.pos (step s).dir) = _
    rw [hd]
    unfold weight move
    simp only
    omega
  have hp := ha.trans (axisParity_step s).symm
  unfold axisParity at hp
  rw [hd] at hp
  change (B+1)%2 = (weight (step s).pos + 1)%2 at hp
  simp only [launches,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem invariant_step {good : Nat → Bool} {X B : Int} {s : State}
    (hc : Closed good) (hi : ∃ f, Accepted good X B f s)
    (hs : B ≤ weight s.pos ∧ weight s.pos ≤ B+10)
    (hs' : B ≤ weight (step s).pos ∧ weight (step s).pos ≤ B+10)
    (ha : (B+1)%2 = axisParity s) (hn : ¬AtSeed B s) :
    ∃ f, Accepted good X B f (step s) := by
  by_cases hw : s.pos.1 < X
  · obtain ⟨b,hb,hg⟩ := (accepted_west_iff hw hs).mp hi
    have hb' : CellMask X B (step s).board b := hb.west hw
    by_cases hw' : (step s).pos.1 < X
    · exact (accepted_west_iff hw' hs').mpr ⟨b,hb',hg⟩
    obtain ⟨hX,hd,hy⟩ := launch_mem hw (by omega : X ≤ (step s).pos.1) hs.1 hs'.2 ha
    obtain ⟨f,hf⟩ := hc.2 b hg _ hy
    refine ⟨f,(accepted_iff hb' f).mpr ?_⟩
    rwa [hX,Int.sub_self,hd]
  · obtain ⟨_,hf⟩ := hi
    obtain ⟨k,_,hk⟩ := (accepted_east hf (by omega) hs).resolve_left hn
    exact ⟨k,hk⟩

/-- At any blank eastern cut, after arbitrary west renewals, permanent
east escape forces a seed.  West-side board cells can be arbitrary. -/
theorem closed_hits_seed {good : Nat → Bool} {X B : Int} {s : State}
    (hc : Closed good) (hw : s.pos.1 < X) (hb : CellMask X B s.board 0)
    (ha : (B+1)%2 = axisParity s)
    (hs : ∀ j, B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10)
    (he : ∃ T, ∀ j, T ≤ j → X ≤ (run s j).pos.1) :
    ∃ n, AtSeed B (run s n) := by
  apply Classical.byContradiction
  intro hn
  have hi (t : Nat) : ∃ f, Accepted good X B f (run s t) := by
    induction t with
    | zero => exact (accepted_west_iff hw (hs 0)).mpr ⟨0,hb,hc.1⟩
    | succ t ih =>
      exact invariant_step hc ih (hs t) (hs (t+1)) (ha.trans (axisParity_run s t).symm)
        (fun h => hn ⟨t,h⟩)
  obtain ⟨T,hT⟩ := he
  obtain ⟨_,hf⟩ := hi T
  obtain ⟨j,_,hj⟩ := accepted_hits hf (fun j => by rw [← run_add]; exact hT _ (by omega))
    (fun j => by rw [← run_add]; exact hs _)
  exact hn ⟨T+j,by rwa [run_add]⟩

theorem standard_of_suffix {s : State} {n T : Nat} {v : Point}
    (h : StandardHighwayFrom (run s n) T v) : StandardHighwayFrom s (n+T) v := by
  constructor
  · intro j hj
    have h' := h.1 (j-n) (by omega)
    rw [← run_add, ← run_add, show n+(j-n)=j by omega,show n+(j-n+104)=j+104 by omega] at h'
    exact h'
  · intro j
    have h' := h.2 j
    unfold readColor at h' ⊢
    rwa [← run_add, ← Nat.add_assoc] at h'

theorem east_standard_of_closed {good : Nat → Bool} {B : Int} {s : State}
    (hc : Closed good) (hf : FiniteSupport s.board)
    (hs : ∀ j, B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10)
    (he : EscapesEast s) : ∃ T, StandardHighwayFrom s T (2,-2) := by
  obtain ⟨X,hw,hw'⟩ := fresh_east_cut hf
  have hb : CellMask X B s.board 0 := by
    intro p hp _ _
    simp [hw' p hp]
  have ha := WhiteBarrier.tight_strip_axis s hf B 0 (fun j _ => hs j)
  obtain ⟨T,hT⟩ := he X
  obtain ⟨n,hw,hd,hm⟩ := closed_hits_seed hc hw hb ha hs ⟨T,fun j hj => Int.le_of_lt (hT j hj)⟩
  obtain ⟨t,ht⟩ := canonical_seed (s := run s n) rfl hw hd hm
  exact ⟨n+t,standard_of_suffix ht⟩

theorem standard_of_closed {good : Nat → Bool} {B : Int} {s : State}
    (hc : Closed good) (hf : FiniteSupport s.board)
    (hs : ∀ j, B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10) :
    ∃ T v, (v = (2,-2) ∨ v = (-2,2)) ∧ StandardHighwayFrom s T v := by
  rcases strip_escapes_one_end s B 10 hs with he | hw
  · obtain ⟨T,hT⟩ := east_standard_of_closed hc hf hs he
    exact ⟨T,_,Or.inl rfl,hT⟩
  · have hs' (j : Nat) : -B-10 ≤ weight (run (rotateState .south s) j).pos ∧
        weight (run (rotateState .south s) j).pos ≤ -B-10+10 := by
      rw [rotate_run]
      have h := hs j
      simp only [weight,rotateState,rotatePoint] at h ⊢
      omega
    have he' : EscapesEast (rotateState .south s) := by
      intro x
      obtain ⟨n,hn⟩ := hw (-x)
      refine ⟨n,?_⟩
      intro t ht
      rw [rotate_run]
      change x < -(run s t).pos.1
      have := hn t ht
      omega
    obtain ⟨T,hT⟩ := east_standard_of_closed hc (finiteSupport_rotate hf .south) hs' he'
    have h := hT.rotate .south
    rw [rotate_south_twice] at h
    exact ⟨T,(-2,2),Or.inr rfl,h⟩

/-- Finite executable check implies the desired classification, not just
translating periodicity. An unchecked enumeration does not supply `hc`. -/
theorem eventual_standard_of_checkSet {f : Nat} {S : Std.HashSet Nat} {s : State}
    (hc : checkSet f S = true) (hf : FiniteSupport s.board) (B : Int) (N : Nat)
    (hs : ∀ j, N ≤ j → B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10) :
    ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  have hs' (j : Nat) : B ≤ weight (run (run s N) j).pos ∧
      weight (run (run s N) j).pos ≤ B+10 := by rw [← run_add]; exact hs _ (by omega)
  obtain ⟨t,v,hv,hh⟩ := standard_of_closed (closed_of_checkSet hc) (finiteSupport_run s hf N) hs'
  exact ⟨N+t,v,by rcases hv with rfl | rfl <;> simp [DiagonalDrift],standard_of_suffix hh⟩

#print axioms closed_hits_seed
#print axioms east_standard_of_closed
#print axioms standard_of_closed
#print axioms eventual_standard_of_checkSet
end LangtonsAnt.WidthTen
