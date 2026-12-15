import BlackCountBound2

/-!
# Read suffixes stamped by the running black-event count

Record the W previous reads at each of n+1 snapshot times and
stamp that suffix by the number of black misses plus black
evictions already charged in the n-transition window. Between
equal stamps all transitions are event-free. The finite-cache
no-return theorem therefore makes these pairs injective.
-/

namespace LangtonsAnt.BlackCountBound.Lexicon

def mark (s : State) (W a i : Nat) :=
  (sumFrom (eventMass s W) a i).toNat

def label (s : State) (W a i : Nat) :=
  (readSuffix s W (a+i), mark s W a i)

variable {s : State} {W a i j n : Nat}

theorem mass (s : State) (W a i : Nat) :
    (mark s W a i : Int) = sumFrom (eventMass s W) a i :=
  Int.toNat_of_nonneg (sumFrom_nonneg (eventMass_nonneg s W) a i)

theorem events (s : State) (W a i : Nat) :
    (mark s W a i : Int) = missCount s W a i + evictionCount s W a i := by
  rw [mass,sumFrom_eventMass]

theorem split (s : State) (W a i j : Nat) :
    mark s W a (i+j) = mark s W a i + mark s W (a+i) j := by
  have ht := sumFrom_add (eventMass s W) a i j
  rw [←mass,←mass,←mass] at ht
  omega

theorem mono (s : State) (W a : Nat) (h : i≤j) :
    mark s W a i ≤ mark s W a j := by
  have ht := split s W a i (j-i)
  rw [Nat.add_sub_of_le h] at ht
  omega

theorem empty (he : mark s W a n=0) (hi : i<n) :
    cacheMissBit s W (a+i)=false ∧ cacheEviction s W (a+i)=[] := by
  have ht := term_le_sumFrom (eventMass_nonneg s W) (a:=a) hi
  rw [←mass,he] at ht
  unfold eventMass bitInt at ht
  cases hb : cacheMissBit s W (a+i) <;> simp [hb] at ht
  · exact ⟨rfl,ht⟩
  · omega

theorem strict (s : State) (hW : 0<W) (ha : W≤a) (hij : i<j) :
    label s W a i ≠ label s W a j := by
  intro h
  have he : mark s W a i=mark s W a j := congrArg Prod.snd h
  have hr : readSuffix s W (a+i)=readSuffix s W (a+j) := congrArg Prod.fst h
  have ht := split s W a i (j-i)
  rw [Nat.add_sub_of_le (Nat.le_of_lt hij)] at ht
  have hz : mark s W (a+i) (j-i)=0 := by omega
  have hd := event_free_suffix_ne s hW (a:=a+i) (k:=j-i) (by omega) (by omega)
    (fun _ hk => (empty hz hk).1) (fun _ hk => (empty hz hk).2)
  rw [Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt hij)] at hd
  exact hd hr

theorem injective (s : State) (hW : 0<W) (ha : W≤a) :
    Function.Injective (label s W a) := by
  intro i j h
  rcases Nat.lt_trichotomy i j with hi|hi|hi
  · exact False.elim (strict s hW ha hi h)
  · exact hi
  · exact False.elim (strict s hW ha hi h.symm)

theorem distinct (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    ((List.range (n+1)).map (label s W a)).Nodup :=
  List.Pairwise.map _ (fun _ _ hn h => hn (injective s hW ha h)) List.nodup_range

end LangtonsAnt.BlackCountBound.Lexicon
