import PoseGauge

/-!
# The local contrast of a read-and-turn price table

In a fixed axis class each site has two admissible arrival headings
and two possible read bits. Comparing all four legal moves gives a
necessary congruence on that site's flip coefficient. A four-way
test finds a coefficient whenever one exists.
-/
namespace LangtonsAnt.ReadClock

abbrev TurnToll := Point → Direction → Bool → Int

def TurnLaw (m a : Int) (G : TurnToll) (W : Point → Int) (P : Toll) : Prop :=
  ∀ q d, Allowed a q d → ∀ b,
    m ∣ G q d b + -P (move q (turn b d)) (turn b d) - -P q d - turnSign b * W q

def firstDir (a : Int) (q : Point) : Direction := if Across a q then .east else .north
def secondDir (a : Int) (q : Point) : Direction := if Across a q then .west else .south

def contrast (a : Int) (G : TurnToll) (q : Point) : Int :=
  G q (firstDir a q) false + G q (secondDir a q) false -
  G q (firstDir a q) true - G q (secondDir a q) true

def Solvable (m a : Int) (G : TurnToll) : Prop :=
  ∀ q, ∃ w : Int, m ∣ contrast a G q - 4*w

theorem axes (a : Int) (q : Point) :
    (Across a q ∧ firstDir a q = .east ∧ secondDir a q = .west) ∨
    (¬ Across a q ∧ firstDir a q = .north ∧ secondDir a q = .south) := by
  unfold firstDir secondDir
  by_cases he : Across a q
  · exact Or.inl ⟨he,ite_eq_left he,ite_eq_left he⟩
  · exact Or.inr ⟨he,ite_eq_right he,ite_eq_right he⟩

theorem legal_dirs (a : Int) (q : Point) :
    Allowed a q (firstDir a q) ∧ Allowed a q (secondDir a q) := by
  rcases axes a q with ⟨h,hf,hs⟩|⟨h,hf,hs⟩ <;> rw [hf,hs] <;>
    simp [Allowed,Direction.horizontal] <;> unfold Across at h <;> omega

theorem contrast_order {m a : Int} {G : TurnToll} {W : Point → Int} {P : Toll}
    (h : TurnLaw m a G W P) (q : Point) : m ∣ contrast a G q - 4*W q := by
  obtain ⟨hu,hv⟩ := legal_dirs a q
  have hx := Int.dvd_sub (h q _ hu false) (h q _ hu true)
  have hy := Int.dvd_sub (h q _ hv false) (h q _ hv true)
  apply carry (Int.dvd_add hx hy)
  unfold contrast
  rcases axes a q with ⟨_,hf,hs⟩|⟨_,hf,hs⟩ <;> rw [hf,hs] <;>
    simp [turnSign,turn,Direction.left,Direction.right] <;> omega

theorem local_solvable {m a : Int} {G : TurnToll} {W : Point → Int} {P : Toll}
    (h : TurnLaw m a G W P) : Solvable m a G := fun q => ⟨_,contrast_order h q⟩

def portion (m k : Int) : Int :=
  if k%4=0 then k/4
  else if (k-m)%4=0 then (k-m)/4
  else if (k-2*m)%4=0 then (k-2*m)/4
  else (k-3*m)/4

theorem portion_valid {m k : Int} (h : ∃ w : Int, m ∣ k - 4*w) :
    m ∣ k - 4*portion m k := by
  have hh : k%4=0 ∨ (k-m)%4=0 ∨ (k-2*m)%4=0 ∨ (k-3*m)%4=0 := by
    obtain ⟨w,j,hj⟩ := h
    have hx := Int.mul_emod m j 4
    have hr : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
    rcases hr with he|he|he|he <;> rw [he] at hx <;> omega
  unfold portion
  split
  · exact ⟨0,by omega⟩
  split
  · exact ⟨1,by omega⟩
  split
  · exact ⟨2,by omega⟩
  · exact ⟨3,by omega⟩

def share (m a : Int) (G : TurnToll) (q : Point) : Int :=
  portion m (contrast a G q)

theorem share_order {m a : Int} {G : TurnToll} (h : Solvable m a G) (q : Point) :
    m ∣ contrast a G q - 4*share m a G q := portion_valid (h q)

end LangtonsAnt.ReadClock
