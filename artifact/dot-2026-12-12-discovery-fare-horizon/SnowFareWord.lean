import SnowFareActive

/-!
# Exact supports for finite query words

Compute sites in the normalized origin/north frame. Each newly
queried site gets its initial color from the corresponding read.
Successive queries of the same site must have opposite bits.
There is no restriction on the terminal position after the reads.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Fare.Word
open Ink Review Survey

def atSite (xs : List Bool) (i : Nat) := wordPos (bits xs) i

def unused (xs : List Bool) (i : Nat) :=
  (List.range i).all fun j => decide (atSite xs j≠atSite xs i)

def nextAt (xs : List Bool) (i j : Nat) :=
  decide (atSite xs j=atSite xs i) &&
  (List.range j).all fun k => decide (i<k → atSite xs k≠atSite xs i)

def parity (xs : List Bool) :=
  (List.range xs.length).all fun j =>
    (List.range j).all fun i => decide (nextAt xs i j=true → bits xs j≠bits xs i)

def visits (xs : List Bool) := (List.range xs.length).filter (unused xs)

def volume (xs : List Bool) := (visits xs).length

def seed (xs : List Bool) : FiniteState :=
  ⟨((visits xs).filter (bits xs)).map (atSite xs),(0,0),.north⟩

def ink (xs : List Bool) := (seed xs).black.length

variable {xs : List Bool} {i j l : Nat} {s : State}

theorem unused_iff : unused xs i=true ↔ ∀ k, k<i → atSite xs k≠atSite xs i := by
  simp only [unused,List.all_eq_true,List.mem_range,decide_eq_true_eq]

theorem nextAt_iff : nextAt xs i j=true ↔
    atSite xs j=atSite xs i ∧ ∀ k, k<j → i<k → atSite xs k≠atSite xs i := by
  simp only [nextAt,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq]

theorem parity_iff : parity xs=true ↔
    ∀ j, j<xs.length → ∀ i, i<j → nextAt xs i j=true → bits xs j≠bits xs i := by
  simp only [parity,List.all_eq_true,List.mem_range,decide_eq_true_eq]

private theorem latest (p : Nat → Point) (z : Point) (j : Nat) :
    (∀ i, i<j → p i≠z) ∨ ∃ i, i<j ∧ p i=z ∧ ∀ k, k<j → i<k → p k≠z := by
  induction j with
  | zero => exact .inl (fun i hi => (Nat.not_lt_zero i hi).elim)
  | succ j ih =>
    by_cases h : p j=z
    · exact .inr ⟨j,by omega,h,fun k h₁ h₂ => by omega⟩
    rcases ih with hh|⟨i,hi,he,hg⟩
    · left
      intro i hi
      by_cases e : i=j
      · rwa [e]
      exact hh i (by omega)
    · refine .inr ⟨i,by omega,he,?_⟩
      intro k hk hl
      by_cases e : k=j
      · rwa [e]
      exact hg k (by omega) hl

theorem casesAt (xs : List Bool) (j : Nat) :
    unused xs j=true ∨ ∃ i, i<j ∧ nextAt xs i j=true := by
  rcases latest (atSite xs) (atSite xs j) j with hh|⟨i,hi,he,hg⟩
  · exact .inl (unused_iff.mpr hh)
  exact .inr ⟨i,hi,nextAt_iff.mpr ⟨he.symm,by rw [he];exact hg⟩⟩

theorem exactly {p : Point} : p∈(seed xs).black ↔
    ∃ i, i<xs.length ∧ unused xs i=true ∧ bits xs i=true ∧ atSite xs i=p := by
  simp only [seed,visits,List.mem_map,List.mem_filter,List.mem_range,and_assoc]

theorem nodup (xs : List Bool) : (seed xs).black.Nodup := by
  unfold seed visits
  apply List.pairwise_map.mpr
  apply ((List.pairwise_lt_range.filter _).filter _).imp_of_mem
  intro i j _ hj hij
  exact unused_iff.mp (List.mem_filter.mp (List.mem_filter.mp hj).1).2 i hij

theorem first_bit (hi : i<xs.length) (hu : unused xs i=true) :
    (seed xs).toState.board (atSite xs i)=bits xs i := by
  apply Bool.eq_iff_iff.mpr
  change decide (atSite xs i∈(seed xs).black)=true ↔ _
  rw [decide_eq_true_eq,exactly]
  constructor
  · rintro ⟨j,_,hj,hb,he⟩
    have e : j=i := by
      apply Nat.le_antisymm
      · exact Nat.le_of_not_lt (fun h => unused_iff.mp hj i h he.symm)
      · exact Nat.le_of_not_lt (fun h => unused_iff.mp hu j h he)
    rwa [←e]
  · exact fun hb => ⟨i,hi,hu,hb,rfl⟩

theorem located (h : ∀ i, i<l → bits xs i=readColor s i) (hj : j≤l) :
    atSite xs j=wordPos (readColor s) j := by
  exact congrArg Prod.fst (wordTrace_congr (n:=j) (w:=bits xs) (u:=readColor s)
    (fun i hi => h i (by omega)))

theorem framed (h : ∀ i, i<l → bits xs i=readColor s i) (hi : i≤l) (hj : j≤l) :
    atSite xs i=atSite xs j ↔ (run s i).pos=(run s j).pos := by
  rw [located h hi,located h hj,frame_eq]

theorem first_live (h : ∀ i, i<l → bits xs i=readColor s i) (hj : j≤l) :
    unused xs j=true ↔ First s j := by
  rw [unused_iff]
  exact ⟨fun ha i hi he => ha i hi ((framed h (by omega : i≤l) hj).mpr he),
    fun ha i hi he => ha i hi ((framed h (by omega : i≤l) hj).mp he)⟩

theorem forced (h : ∀ i, i<j → bits xs i=readColor s i)
    (hi : i<j) (hn : nextAt xs i j=true) : readColor s j≠readColor s i := by
  obtain ⟨he,hg⟩ := nextAt_iff.mp hn
  have hpos := (framed h (Nat.le_refl j) (Nat.le_of_lt hi)).mp he
  exact Erased.clean s i j hi hpos
    (fun k hk hk' e => hg k hk' hk ((framed h (Nat.le_of_lt hk') (Nat.le_of_lt hi)).mpr e))

theorem knows (hx : Shows s xs) : ∀ i, i<xs.length → bits xs i=readColor s i := by
  intro i hi
  simp only [bits,hx i hi,Option.getD_some]

theorem accepts (hx : Shows s xs) : parity xs=true := by
  apply parity_iff.mpr
  intro j hj i hi hn
  rw [knows hx i (by omega),knows hx j hj]
  exact forced (s:=s) (xs:=xs) (fun k hk => knows hx k (by omega)) hi hn

theorem build_bits (h : parity xs=true) (j : Nat) (hj : j<xs.length) :
    bits xs j=readColor (seed xs).toState j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have h₀ : ∀ i, i<j → bits xs i=readColor (seed xs).toState i :=
      fun i hi => ih i hi (by omega)
    rcases casesAt xs j with hu|⟨i,hi,hn⟩
    · have he : (run (seed xs).toState j).pos=atSite xs j := by
        rw [(frame_position _ _).1,located h₀ (Nat.le_refl j)]
        change addPoint (0,0) (rotatePoint .north (wordPos (readColor (seed xs).toState) j))=_
        simp [rotatePoint,addPoint]
      rw [((first_live h₀ (Nat.le_refl j)).mp hu).ink,he,first_bit hj hu]
    · have h₁ := parity_iff.mp h j hj i hi hn
      have h₂ := forced h₀ hi hn
      rw [h₀ i hi] at h₁
      cases ha : bits xs j <;> cases hb : readColor (seed xs).toState j <;>
        cases hc : readColor (seed xs).toState i <;> simp [ha,hb,hc] at h₁ h₂ ⊢

theorem build (h : parity xs=true) : Shows (seed xs).toState xs := by
  intro i hi
  have he := build_bits h i hi
  simp only [bits,List.getElem?_eq_getElem hi,Option.getD_some] at he
  rw [List.getElem?_eq_getElem hi,he]

theorem exact_iff : parity xs=true ↔ ∃ s, Shows s xs :=
  ⟨fun h => ⟨_,build h⟩,fun ⟨_,h⟩ => accepts h⟩

#print axioms casesAt
#print axioms nodup
#print axioms first_bit
#print axioms forced
#print axioms accepts
#print axioms build
#print axioms exact_iff
end LangtonsAnt.Oblique.Clock.Snow.Winding.Fare.Word
