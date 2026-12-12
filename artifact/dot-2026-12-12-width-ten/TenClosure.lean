import TenFrontier

/-!
Reusable closure certificate for width-ten renewal histories. A candidate
frontier set may include masks not produced by actual west-side dynamics:
we quantify over *every* parity-compatible launch, and check all exits.
-/
namespace LangtonsAnt.WidthTen

def launches : List Int := [2,4,6,8,10]

def safe (good : Nat → Bool) : Outcome → Bool
  | .wall | .seed => true
  | .west b _ => good b
  | .timeout => false

def Closed (good : Nat → Bool) : Prop :=
  good 0 = true ∧ ∀ b, good b = true → ∀ y ∈ launches,
    ∃ f, safe good (go f b 0 y .east) = true

def checkSet (f : Nat) (S : Std.HashSet Nat) : Bool :=
  S.contains 0 && S.toList.all (fun b =>
    launches.all (fun y => safe S.contains (go f b 0 y .east)))

theorem checkSet_iff (f : Nat) (S : Std.HashSet Nat) :
    checkSet f S = true ↔
    S.contains 0 = true ∧ ∀ b, S.contains b = true → ∀ y ∈ launches,
      safe S.contains (go f b 0 y .east) = true := by
  simp only [checkSet, Bool.and_eq_true, List.all_eq_true, Std.HashSet.mem_toList,
    Std.HashSet.contains_iff_mem]

theorem closed_of_checkSet {f : Nat} {S : Std.HashSet Nat} (h : checkSet f S = true) :
    Closed S.contains := by
  obtain ⟨h0,hc⟩ := (checkSet_iff f S).mp h
  exact ⟨h0,fun b hb y hy => ⟨f,hc b hb y hy⟩⟩

def Accepted (good : Nat → Bool) (X B : Int) (f : Nat) (s : State) : Prop :=
  ∃ r : Outcome, Physical X B f s r ∧ safe good r = true

theorem accepted_iff {good : Nat → Bool} {X B : Int} {s : State} {b : Nat}
    (hb : CellMask X B s.board b) (f : Nat) :
    Accepted good X B f s ↔ safe good (go f b (s.pos.1-X) (weight s.pos-B) s.dir) = true := by
  constructor
  · rintro ⟨r,hr,hs⟩
    rwa [(go_exact hb f r).mpr hr]
  · intro h
    exact ⟨_,(go_exact hb f _).mp rfl,h⟩

theorem accepted_west_iff {good : Nat → Bool} {X B : Int} {s : State}
    (hx : s.pos.1 < X) (hs : B ≤ weight s.pos ∧ weight s.pos ≤ B+10) :
    (∃ f, Accepted good X B f s) ↔ ∃ b, CellMask X B s.board b ∧ good b = true := by
  constructor
  · rintro ⟨f,r,hr,hsa⟩
    cases f with
    | zero => change Outcome.timeout = r at hr; subst r; contradiction
    | succ f =>
      rw [Physical, ite_eq_right (by omega), ite_eq_left hx] at hr
      obtain ⟨b,hb,rfl⟩ := hr
      exact ⟨b,hb,hsa⟩
  · rintro ⟨b,hb,hg⟩
    refine ⟨1, .west b (weight s.pos-B), ?_, hg⟩
    rw [Physical, ite_eq_right (by omega), ite_eq_left hx]
    exact ⟨b,hb,rfl⟩

theorem accepted_east {good : Nat → Bool} {X B : Int} {s : State} {f : Nat}
    (ha : Accepted good X B f s) (hx : X ≤ s.pos.1)
    (hs : B ≤ weight s.pos ∧ weight s.pos ≤ B+10) :
    AtSeed B s ∨ ∃ k, f = k+1 ∧ Accepted good X B k (step s) := by
  obtain ⟨r,hr,hsa⟩ := ha
  cases f with
  | zero => change Outcome.timeout = r at hr; subst r; contradiction
  | succ f =>
    rw [Physical, ite_eq_right (by omega), ite_eq_right (by omega)] at hr
    rcases hr with ⟨h,_⟩ | ⟨_,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨f,rfl,r,h,hsa⟩

theorem accepted_hits {good : Nat → Bool} {X B : Int} {s : State} {f : Nat}
    (ha : Accepted good X B f s) (he : ∀ j, X ≤ (run s j).pos.1)
    (hs : ∀ j, B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10) :
    ∃ t, t < f ∧ AtSeed B (run s t) := by
  induction f generalizing s with
  | zero =>
    obtain ⟨r,hr,hsa⟩ := ha
    change Outcome.timeout = r at hr
    subst r
    contradiction
  | succ f ih =>
    rcases accepted_east ha (he 0) (hs 0) with h | ⟨k,hk,h⟩
    · exact ⟨0,by omega,h⟩
    have heq : k = f := by omega
    subst k
    have he' (j : Nat) : run (step s) j = run s (1+j) := (run_add s 1 j).symm
    obtain ⟨t,ht,hh⟩ := ih h (fun j => by rw [he']; exact he _) (fun j => by rw [he']; exact hs _)
    exact ⟨1+t,by omega,by rwa [he'] at hh⟩

#print axioms checkSet_iff
#print axioms closed_of_checkSet
#print axioms accepted_hits
end LangtonsAnt.WidthTen
