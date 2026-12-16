import SignTracePool

/-!
# One common ordinal moves the factor in either direction

Only the source word, the shared symbol and public parameters
enter the decoder. The hint does not need the physical board,
though its encoder uses the positions and headings of the window.
-/

namespace LangtonsAnt.SignTrace

def send (H : List Hint) (X : List Point) (s : State) (a n : Nat) :=
  H.idxOf (hint X s a n)

def readHint (H : List Hint) (k : Nat) : Hint := H[k]?.getD none

def transform (R Q : Board) (c : Bool) (H : List Hint) (k : Nat) (w : Block) :=
  render R Q c (readHint H k) w

def Link (R Q : Board) (c : Bool) (H : List Hint)
    (s : State) (a n K : Nat) :=
  ∃ k<K, transform R Q c H k (word R s a n)=word Q s a n ∧
    transform Q R c H k (word Q s a n)=word R s a n

variable {X : List Point} {s : State} {R Q : Board} {a n K : Nat} {A : Int}
variable {c : Bool} {H : List Hint}

theorem recover (hh : hint X s a n∈H) :
    readHint H (send H X s a n)=hint X s a n := by
  have hl := List.idxOf_lt_length_iff.mpr hh
  rw [readHint,send,List.getElem?_eq_getElem hl,List.getElem_idxOf hl]
  rfl

theorem submit (h : Apart R Q X c) (hh : hint X s a n∈H) (hl : H.length=K) :
    Link R Q c H s a n K := by
  refine ⟨send H X s a n,?_,?_,?_⟩
  · rw [←hl]
    exact List.idxOf_lt_length_iff.mpr hh
  · rw [transform,recover hh,translated h]
  rw [transform,recover hh,back h]

theorem any_window (h : Apart R Q X c) (s : State) (a n : Nat) :
    Link R Q c (pool headings X n) s a n (4*n*X.length+1) :=
  submit h (unrestricted s a n X) (four X n)

theorem fixed_axis (h : Apart R Q X c) (ha : axisParity (run s a)=A) (n : Nat) :
    Link R Q c (pool (oriented A) X n) s a n (2*n*X.length+1) :=
  submit h (common_axis X n ha) (two A X n)

theorem same_orbit (h : Apart R Q X c) (s : State) (a n : Nat) :
    Link R Q c (pool (oriented (axisParity s)) X n) s a n (2*n*X.length+1) :=
  fixed_axis h (axisParity_run _ _) n

theorem absent (h : Apart R Q X c) (ha : ∀ i, i<n → (run s (a+i)).pos∉X) :
    word Q s a n=(word R s a n).map (fun b => b ^^ c) := by
  have hh := first X s a n
  have hn : hint X s a n=none := by
    cases he : hint X s a n with
    | none => rfl
    | some kv =>
      obtain ⟨i,v⟩ := kv
      rw [he] at hh
      exact (ha i hh.1 hh.2.2.1).elim
  rw [←translated h s a n,hn,render]

end LangtonsAnt.SignTrace
