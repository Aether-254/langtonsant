import SuffixInvoice
import CalyxTree

/-!
# Pricing black cache events by the physical read language

The physical dictionary has no heading or position header. Its
elements are precisely the read strings realized at some state;
the suffix at t uses the actual state at t−W. In particular,
substituting the CALYX estimate in this event denominator costs
no additional factor for the initial pose or the cache contents.
-/

namespace LangtonsAnt.BlackCountBound.Lexicon

def count (W : Nat) := (Pigment.Prism.tree W).length

def geometric (W : Nat) := 14*17^W / 10^W

variable {s : State} {W a n : Nat}

theorem repr (s : State) (W t : Nat) :
    Pigment.Ledger.tape (run s (t-W)) W = readSuffix s W t := by
  simp only [Pigment.Ledger.tape,readSuffix,readColor,run_add]
  rfl

theorem physical (s : State) (W t : Nat) : readSuffix s W t∈Pigment.Prism.tree W :=
  Pigment.Prism.tree_iff.mpr ⟨_,repr s W t⟩

theorem all_words (s : State) (W a n : Nat) :
    Covers s W a n (Pigment.Prism.tree W) :=
  fun _ _ => physical _ _ _

theorem positive (s : State) (W : Nat) : 0<count W :=
  List.length_pos_of_mem (physical s W 0)

theorem observed_size (s : State) (W a n : Nat) :
    (seen s W a n).length ≤ count W :=
  least (all_words _ _ _ _)

theorem binary (W : Nat) : count W≤2^W := by
  rw [←boolean_suffix_universe_length]
  apply (Pigment.Prism.unique _).length_le_of_subset
  intro w hw
  obtain ⟨s,rfl⟩ := Pigment.Prism.tree_iff.mp hw
  have ht := readSuffix_mem s W W
  rwa [←repr,Nat.sub_self,run_zero] at ht

theorem priced (W : Nat) : count W≤geometric W := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<10))).mpr
  rw [Nat.mul_comm]
  exact Pigment.Calyx.exponential _

theorem event_bound (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    ((n/count W : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n :=
  dictionary hW ha (all_words s W a n)

theorem geometric_bound (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    ((n/geometric W : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n :=
  from_size hW ha (all_words s W a n) (priced W)

theorem event_in_block (s : State) (hW : 0<W) (ha : W≤a) :
    ∃ i<count W, cacheMissBit s W (a+i)=true ∨ cacheEviction s W (a+i)≠[] := by
  have hp := positive s W
  have ht := bound hW ha (all_words s W a (count W))
  change count W/count W ≤ mark s W a (count W) at ht
  rw [Nat.div_self hp] at ht
  apply Classical.byContradiction
  intro hf
  have hz : ∀ k, k≤count W → mark s W a k=0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hu : cacheMissBit s W (a+k)=false := by
        cases he : cacheMissBit s W (a+k) with
        | true => exact False.elim (hf ⟨k,hk,.inl he⟩)
        | false => rfl
      have he : cacheEviction s W (a+k)=[] :=
        Classical.byContradiction (fun hn => hf ⟨k,hk,.inr hn⟩)
      have hi := ih (by omega)
      unfold mark at hi ⊢
      simpa only [sumFrom,eventMass,bitInt,hu,he,List.length_nil,
        Bool.false_eq_true,ite_false,Int.natCast_zero,Int.add_zero] using hi
  have := hz _ (Nat.le_refl _)
  omega

end LangtonsAnt.BlackCountBound.Lexicon
