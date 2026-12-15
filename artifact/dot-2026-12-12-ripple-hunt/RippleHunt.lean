import RippleStop

/-!
# A paired-budget search for signals consistent with both keys

The history stores the most recent post-flip color at each queried
site (new entries shadow older ones). Known sites make a deterministic
move. Each unknown site consumes one unit of exactly one budget.
-/
namespace LangtonsAnt.Ripple.Hunt

abbrev Memory := List (Point × Bool)

def peek (p : Point) : Memory → Option Bool
  | [] => none
  | (q,c)::L => if p=q then some c else peek p L

def hunt : Nat → Point → Direction → Memory → Nat → Nat → Bool
  | 0,_,_,_,_,_ => true
  | n+1,p,d,L,A,B =>
    let jump := fun c a b =>
      hunt n (move p (turn c d)) (turn c d) ((p,!c)::L) a b
    match peek p L with
    | some c => jump c A B
    | none =>
      (0 < A && jump (price p true) (A-1) B) ||
      (0 < B && jump (price p false) A (B-1))

def seek (m q n : Nat) := hunt n (0,0) .north [] m q

variable {a : State} {u : Nat → Bool} {L : Memory} {i n A B : Nat}

def Matches (a : State) (i : Nat) (L : Memory) :=
  ∀ p, peek p L=if p∈roll (readColor a) i then some ((run a i).board p) else none

theorem advance (hp : a.pos=(0,0)) (hd : a.dir=.north) (h : Matches a i L) :
    Matches a (i+1) (((run a i).pos,!readColor a i)::L) := by
  intro p
  have he : p∈roll (readColor a) (i+1) ↔ p=(run a i).pos ∨ p∈roll (readColor a) i := by
    rw [roll,wordPos_reads hp hd]
    by_cases h' : (run a i).pos ∈ roll (readColor a) i
    · simp only [h',↓reduceIte]
      exact ⟨Or.inr,fun hh => hh.elim (by rintro rfl;exact h') id⟩
    · simp [h']
  by_cases ha : p=(run a i).pos
  · subst p
    simp [peek,he,run_succ,step,readColor]
  · simp only [peek,ha,↓reduceIte,he,false_or,h p]
    rw [run_succ,step]
    simp only [flip_other _ ha]

theorem known (hp : a.pos=(0,0)) (hd : a.dir=.north)
    (hc : ∀ j, u j≠readColor a j) (he : (run a i).pos∈roll (readColor a) i) :
    bill (readColor a) (i+1)=bill (readColor a) i ∧ bill u (i+1)=bill u i := by
  have h₁ : wordPos (readColor a) i∈roll (readColor a) i := by rwa [wordPos_reads hp hd]
  have h₂ := (reflected_mem hc i).mpr h₁
  simp only [bill,invoice,h₁,h₂,↓reduceIte,and_self]

theorem fresh (hp : a.pos=(0,0)) (hd : a.dir=.north)
    (hc : ∀ j, u j≠readColor a j) (he : (run a i).pos∉roll (readColor a) i) :
    let t := if price (run a i).pos (readColor a i) then 1 else 0
    bill (readColor a) (i+1)=bill (readColor a) i+t ∧ bill u (i+1)+t=bill u i+1 := by
  have hb : bill (readColor a) (i+1)=bill (readColor a) i+
      if price (run a i).pos (readColor a i) then 1 else 0 := by
    rw [bill,bill,invoice,wordPos_reads hp hd]
    simp only [he,↓reduceIte]
    split <;> rfl
  have hh := split_bill hc (i+1)
  have ht := split_bill hc i
  rw [roll,wordPos_reads hp hd] at hh
  simp only [he,↓reduceIte,List.length_cons] at hh
  exact ⟨hb,by omega⟩

theorem price_twice (p : Point) (c : Bool) : price p (price p c)=c := by
  simp [price]; split <;> simp

end LangtonsAnt.Ripple.Hunt
