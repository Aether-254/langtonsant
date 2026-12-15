import RippleFinite
import PeriodicWord

/-!
# Reading a finite prefix with the two possible keys

A hypothesis w describes a normalized pose sequence from the first
interior read. Count only black *first visits*, not all black reads.
The predecessor at (0,-1) was flipped at time zero, so at that one
site the charged initial color is the opposite of its first interior
read. Taking the other key mirrors the normalized positions and
complements all first-visit bills.
-/
namespace LangtonsAnt.Ripple

def roll (w : Nat → Bool) : Nat → List Point
  | 0 => []
  | n+1 =>
    let L := roll w n
    if wordPos w n∈L then L else wordPos w n :: L

def heel : Point := (0,-1)

def price (p : Point) (c : Bool) := if p=heel then !c else c

def invoice (w : Nat → Bool) : Nat → List Point
  | 0 => []
  | n+1 =>
    if wordPos w n∈roll w n then invoice w n
    else if price (wordPos w n) (w n) then wordPos w n :: invoice w n else invoice w n

def bill (w : Nat → Bool) (n : Nat) := (invoice w n).length

def guess (x : Nat → Bool) (k : Bool) := fun i => delta x i ^^ k

def estimate (x : Nat → Bool) (n : Nat) : Bool :=
  decide (bill (guess x true) n < bill (guess x false) n)

theorem mem_roll {p : Point} {w : Nat → Bool} {n : Nat} :
    p∈roll w n ↔ ∃ i, i<n ∧ wordPos w i=p := by
  induction n with
  | zero => simp [roll]
  | succ n ih =>
    have h : p∈roll w (n+1) ↔ p=wordPos w n ∨ p∈roll w n := by
      rw [roll]
      by_cases he : wordPos w n∈roll w n
      · simp only [he,↓reduceIte]
        exact ⟨Or.inr,fun h => h.elim (by rintro rfl; exact he) id⟩
      · simp [he]
    rw [h,ih]
    constructor
    · rintro (rfl|⟨i,hi,hp⟩)
      · exact ⟨n,by omega,rfl⟩
      · exact ⟨i,by omega,hp⟩
    · rintro ⟨i,hi,hp⟩
      by_cases e : i=n
      · exact .inl (e ▸ hp.symm)
      · exact .inr ⟨i,by omega,hp⟩

theorem roll_clean (w : Nat → Bool) (n : Nat) : (roll w n).Nodup := by
  induction n with
  | zero => simp [roll]
  | succ n ih =>
    by_cases h : wordPos w n∈roll w n <;> simp [roll,h,ih]

theorem roll_mono (w : Nat → Bool) {m n : Nat} (h : m≤n) :
    roll w m⊆roll w n := by
  intro p hp
  obtain ⟨i,hi,he⟩ := mem_roll.mp hp
  exact mem_roll.mpr ⟨i,by omega,he⟩

theorem reflected_word {w u : Nat → Bool} (h : ∀ i, u i ≠ w i) (n : Nat) :
    wordPos u n=mirror (wordPos w n) ∧
    (wordTrace u n).2=swap (wordTrace w n).2 := by
  induction n with
  | zero => exact ⟨by simp [wordPos,wordTrace,mirror],rfl⟩
  | succ n ih =>
    simp only [wordPos,wordTrace] at ih ⊢
    rw [ih.1,ih.2,swap_turn _ (Ne.symm (h n)),mirror_move]
    exact ⟨rfl,rfl⟩

theorem reflected_mem {w u : Nat → Bool} (h : ∀ i, u i ≠ w i) (n : Nat) :
    wordPos u n∈roll u n ↔ wordPos w n∈roll w n := by
  rw [mem_roll,mem_roll]
  constructor
  · rintro ⟨i,hi,he⟩
    rw [(reflected_word h n).1,(reflected_word h i).1] at he
    exact ⟨i,hi,by simpa only [twice_mirror] using congrArg mirror he⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨i,hi,by rw [(reflected_word h n).1,(reflected_word h i).1,he]⟩

theorem price_flip (p : Point) {a b : Bool} (h : a ≠ b) :
    price (mirror p) a ≠ price p b := by
  have hm : mirror p=heel ↔ p=heel := by
    constructor
    · intro e
      simpa only [twice_mirror,show mirror heel=heel by simp [mirror,heel]] using congrArg mirror e
    · rintro rfl; simp [mirror,heel]
  simp only [price,hm]
  by_cases e : p=heel <;> simp [e,h]

theorem split_bill {w u : Nat → Bool} (h : ∀ i, u i ≠ w i) (n : Nat) :
    bill w n + bill u n = (roll w n).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold bill at *
    rw [invoice,invoice,roll]
    by_cases he : wordPos w n ∈ roll w n
    · simp [reflected_mem h,he,ih]
    · simp only [reflected_mem h,he,↓reduceIte,List.length_cons]
      have hn := price_flip (wordPos w n) (h n)
      rw [(reflected_word h n).1]
      cases hw : price (wordPos w n) (w n) <;>
        cases hu : price (mirror (wordPos w n)) (u n) <;>
        simp [hw,hu] at hn ⊢ <;> omega

theorem opposite_guess (x : Nat → Bool) (k : Bool) (n : Nat) :
    guess x (!k) n ≠ guess x k n := by
  unfold guess
  cases k <;> cases delta x n <;> decide

theorem by_majority {x : Nat → Bool} {k : Bool} {n : Nat}
    (h : 2*bill (guess x k) n < (roll (guess x k) n).length) :
    estimate x n=k := by
  have hsum := split_bill (opposite_guess x k) n
  unfold estimate
  cases k <;> simp only [Bool.not_false,Bool.not_true] at hsum <;> simp <;> omega

end LangtonsAnt.Ripple
