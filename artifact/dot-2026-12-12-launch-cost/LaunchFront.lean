import LaunchBill

/-!
# The six incomparable launch prices

At every prescribed positive launch time, six gap choices suffice
for the unrestricted joint price frontier. Each corner also forces
the gap uniquely. The two marginal budgets have especially simple
sharp tests.
-/
namespace LangtonsAnt.Onset.Cost

def frontier : List Nat := [23,24,33,96,101,102]

theorem pareto :
    (∀ g ∈ delays, ∃ h ∈ frontier, Permits (tariff h) (tariff g)) ∧
    (∀ h ∈ frontier, h ∈ delays ∧ ∀ g ∈ delays, Permits (tariff g) (tariff h) → g=h) := by
  decide +kernel

theorem unique (t : Nat) {h : Nat} (hh : h ∈ frontier) (g : Nat) :
    Achieved t g (tariff h) ↔ g=h := by
  obtain ⟨hc,he⟩ := pareto.2 _ hh
  rw [classification]
  constructor
  · exact fun a => he _ a.1 a.2
  · rintro rfl
    exact ⟨hc,by unfold Permits;omega⟩

theorem joint (t : Nat) (b : Caps) :
    (∃ g, Achieved t g b) ↔
    Permits ⟨14,6,13,6⟩ b ∨
    Permits ⟨13,7,14,6⟩ b ∨
    Permits ⟨16,4,17,4⟩ b ∨
    Permits ⟨16,5,15,4⟩ b ∨
    Permits ⟨15,5,14,5⟩ b ∨
    Permits ⟨14,6,15,5⟩ b := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨hd,hb⟩ := (classification t g b).mp hg
    obtain ⟨i,hi,he⟩ := pareto.1 g hd
    have h : Permits (tariff i) b := by unfold Permits at hb he ⊢;omega
    simp only [frontier,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))
  · rintro (h|h|h|h|h|h)
    · exact ⟨23,(classification t 23 b).mpr ⟨by decide,h⟩⟩
    · exact ⟨24,(classification t 24 b).mpr ⟨by decide,h⟩⟩
    · exact ⟨33,(classification t 33 b).mpr ⟨by decide,h⟩⟩
    · exact ⟨96,(classification t 96 b).mpr ⟨by decide,h⟩⟩
    · exact ⟨101,(classification t 101 b).mpr ⟨by decide,h⟩⟩
    · exact ⟨102,(classification t 102 b).mpr ⟨by decide,h⟩⟩

theorem can_fit (s : State) (hs : FiniteSupport s.board) : ∃ m r, Fits s m r := by
  obtain ⟨l,h⟩ := hs
  have he : ∀ a : List Point, ∃ r, ∀ p ∈ a, Near s.pos p r := by
    intro a
    induction a with
    | nil => exact ⟨0,by simp⟩
    | cons q a ih =>
      obtain ⟨r,hr⟩ := ih
      let d := (q.1-s.pos.1).natAbs + (q.2-s.pos.2).natAbs
      refine ⟨r+d,?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl|ha
      · unfold Near d
        omega
      · have := hr p ha
        unfold Near at this ⊢
        omega
  obtain ⟨r,hr⟩ := he l
  exact ⟨l.length,r,l,⟨Nat.le_refl _,hr⟩,h⟩

def Before (t M R : Nat) :=
  ∃ (s : State) (U : Nat), FiniteSupport s.board ∧ Physical s (t+1) ∧ Canonical s U ∧
    Fits (run s t) M R

def At (t M R : Nat) :=
  ∃ (s : State) (U : Nat), FiniteSupport s.board ∧ Physical s (t+1) ∧ Canonical s U ∧
    Fits (run s (t+1)) M R

set_option maxHeartbeats 2500000 in
theorem previous (t M R : Nat) :
    Before t M R ↔ 13≤M ∧ 4≤R ∧ 20≤M+R := by
  constructor
  · rintro ⟨s,U,hf,hp,hc,hm⟩
    obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le (gap hp hc).1
    obtain ⟨m,r,ha⟩ := can_fit _ (finiteSupport_run s hf (t+1))
    have h := (joint t ⟨M,R,m,r⟩).mp ⟨g,s,hf,hp,hc,hm,ha⟩
    simp only [Permits] at h
    omega
  · intro h
    have hx : ∃ g, Achieved t g ⟨M,R,17,6⟩ := by
      rw [joint]
      simp only [Permits]
      omega
    obtain ⟨g,s,hf,hp,hc,hm,_⟩ := hx
    exact ⟨s,_,hf,hp,hc,hm⟩

set_option maxHeartbeats 2500000 in
theorem launch (t M R : Nat) :
    At t M R ↔ 13≤M ∧ 4≤R ∧ 19≤M+R := by
  constructor
  · rintro ⟨s,U,hf,hp,hc,hm⟩
    obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le (gap hp hc).1
    obtain ⟨m,r,ha⟩ := can_fit _ (finiteSupport_run s hf t)
    have h := (joint t ⟨m,r,M,R⟩).mp ⟨g,s,hf,hp,hc,ha,hm⟩
    simp only [Permits] at h
    omega
  · intro h
    have hx : ∃ g, Achieved t g ⟨16,7,M,R⟩ := by
      rw [joint]
      simp only [Permits]
      omega
    obtain ⟨g,s,hf,hp,hc,_,hm⟩ := hx
    exact ⟨s,_,hf,hp,hc,hm⟩

end LangtonsAnt.Onset.Cost
