import TurnRead

/-!
# What a common denominator changes

The number of black reads has best integer modulus two, but
best scaled modulus eight. Another turn toll forces the full
denominator four. For a single specified turn, even a scaled
parity law can fail.
-/
namespace LangtonsAnt.ReadClock

def blackRead : TurnToll := fun _ _ b => if b then 1 else 0

theorem black_contrast (a : Int) (q : Point) : contrast a blackRead q = -2 := by
  simp [contrast,blackRead]

theorem black_signature (a x y : Int) : signature a blackRead x y = 8 := by
  unfold signature
  split <;> simp [contrastSum,black_contrast,blackRead]

theorem black_scaled (a m : Int) : Scalable m a blackRead ↔ m ∣ 8 := by
  rw [scaled_classification]
  constructor
  · intro h
    simpa only [black_signature] using h 0 0
  · intro h x y
    rwa [black_signature]

theorem black_plain (a : Int) :
    (∃ W P, TurnLaw 2 a blackRead W P) ∧
    ∀ m W P, TurnLaw m a blackRead W P → m ∣ 2 := by
  constructor
  · apply (turn_classification _ _ _).mpr
    constructor
    · intro q
      exact ⟨0,by rw [black_contrast];decide⟩
    · intro x y
      rw [black_signature]
      decide
  · intro m W P h
    have hh := (turn_necessary h).2 0 0
    rw [black_signature] at hh
    have he := contrast_order h (0,0)
    rw [black_contrast] at he
    have times (z : Int) : m ∣ 8*z := by
      obtain ⟨u,hu⟩ := hh
      exact ⟨u*z,by rw [hu,Int.mul_assoc]⟩
    have hs := Int.dvd_add he (times (W (0,0)/2))
    by_cases hx : W (0,0)%2 = 0
    · exact carry (Int.dvd_sub (Int.dvd_zero m) hs) (by omega)
    · exact carry (Int.dvd_add hs hh) (by omega)

theorem read_black (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : BoardTrace.Covers s.board (run s n).board xs) :
    readScaled 8 blackRead s (run s n).board xs = turnTotal blackRead s n % 8 :=
  readScaled_run s n hd hc (fun x y => by rw [black_signature];decide)

def positiveWhite : TurnToll := fun _ d b =>
  if (d = .east ∨ d = .north) ∧ b = false then 1 else 0

theorem positive_contrast (a : Int) (q : Point) : contrast a positiveWhite q = 1 := by
  unfold contrast
  rcases axes a q with ⟨_,hf,hs⟩|⟨_,hf,hs⟩ <;> rw [hf,hs] <;> simp [positiveWhite]

theorem positive_signature (a x y : Int) : signature a positiveWhite x y = 4 := by
  unfold signature
  split <;> simp [contrastSum,positive_contrast,positiveWhite]

theorem four_required (a : Int) :
    Scalable 4 a positiveWhite ∧
    ∀ k W P, TurnLaw (k*4) a (scaled k positiveWhite) W P → 4 ∣ k := by
  constructor
  · apply (scaled_classification _ _ _).mpr
    intro x y
    rw [positive_signature]
    decide
  · intro k W P h
    have he := contrast_order h (0,0)
    rw [contrast_scaled,positive_contrast] at he
    have hd : (4:Int) ∣ k*4 := ⟨k,Int.mul_comm _ _⟩
    have := Int.dvd_trans hd he
    omega

def isolated : TurnToll := fun q d b =>
  if q=(0,0) ∧ d = .east ∧ b=false then 1 else 0

theorem no_parity : ¬ Scalable 2 1 isolated := by
  intro h
  have hh := (scaled_classification _ _ _).mp h 0 0
  rw [show signature 1 isolated 0 0 = -1 by decide] at hh
  omega

end LangtonsAnt.ReadClock
