import ExposedMoment

/-!
# Duplicate-free enumeration of the exposed-column ballot language

Bits are ordered from B upward. Membership is exactly the ballot
condition; every exposed fresh endpoint belongs to the language.
This is a necessary test, not a claim that the exterior west dynamics
can realize every word it admits.
-/
namespace LangtonsAnt.ExposedColumn

def segment (X B : Int) (a : Board) (i : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => a (site X B i) :: segment X B a (i+1) n

def paths : Nat → Nat → Int → List (List Bool)
  | 0,_,d => if d=0 then [[]] else []
  | n+1,i,d => if d≤0 then
      (paths n (i+1) d).map (false :: ·) ++
      (paths n (i+1) (d + signed (fun _ => 1) i)).map (true :: ·)
    else []

def count : Nat → Nat → Int → Nat
  | 0,_,d => if d=0 then 1 else 0
  | n+1,i,d => if d≤0 then
      count n (i+1) d + count n (i+1) (d + signed (fun _ => 1) i)
    else 0

def language (m : Nat) := paths (2*m+1) 0 0

def column (X B : Int) (m : Nat) (a : Board) := segment X B a 0 (2*m+1)

theorem paths_length (n i : Nat) (d : Int) : (paths n i d).length = count n i d := by
  induction n generalizing i d with
  | zero => rw [paths,count];split <;> rfl
  | succ n ih =>
    rw [paths,count]
    split
    · simp only [List.length_append,List.length_map,ih]
    · rfl

private theorem nodup_prepend {ls : List (List Bool)} (b : Bool) (h : ls.Nodup) :
    (ls.map (b :: ·)).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact List.Pairwise.imp (fun hab e => hab (List.cons.inj e).2) h

theorem paths_nodup (n i : Nat) (d : Int) : (paths n i d).Nodup := by
  induction n generalizing i d with
  | zero => rw [paths];split <;> simp
  | succ n ih =>
    rw [paths]
    split
    · apply List.nodup_append.mpr
      refine ⟨nodup_prepend _ (ih _ _),nodup_prepend _ (ih _ _),?_⟩
      intro a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      simp
    · simp

private theorem paths_cons (b : Bool) (xs : List Bool) (n i : Nat) (d : Int) :
    b::xs ∈ paths (n+1) i d ↔ d≤0 ∧
      xs ∈ paths n (i+1) (d + if b then signed (fun _ => 1) i else 0) := by
  rw [paths]
  split <;> cases b <;> simp_all <;> omega

theorem segment_iff (X B : Int) (a : Board) (i n : Nat) :
    segment X B a i n ∈ paths n i (prefixMass X B a i) ↔
      prefixMass X B a (i+n)=0 ∧
        ∀ k, i≤k → k≤i+n → prefixMass X B a k≤0 := by
  induction n generalizing i with
  | zero =>
    rw [segment,paths,Nat.add_zero]
    split
    · rename_i h
      refine ⟨fun _ => ⟨h,?_⟩,by simp⟩
      intro k hl hu
      rw [show k=i by omega,h]
      omega
    · simp_all
  | succ n ih =>
    rw [segment,paths_cons]
    have h : prefixMass X B a i +
        (if a (site X B i) then signed (fun _ => 1) i else 0) =
        prefixMass X B a (i+1) := rfl
    rw [h,ih,show i+1+n=i+(n+1) by omega]
    constructor
    · rintro ⟨hd,hz,hm⟩
      refine ⟨hz,fun k hl hu => ?_⟩
      by_cases e : k=i
      · rwa [e]
      exact hm k (by omega) hu
    · rintro ⟨hz,hm⟩
      exact ⟨hm i (by omega) (by omega),hz,fun k hl hu => hm k (by omega) hu⟩

theorem language_iff (X B : Int) (m : Nat) (a : Board) :
    column X B m a ∈ language m ↔ Ballot X B m a := by
  unfold language column
  change _ ∈ paths _ 0 (prefixMass X B a 0) ↔ _
  rw [segment_iff,Nat.zero_add]
  simp [Ballot,mass,value,prefixMass]

theorem language_nodup (m : Nat) : (language m).Nodup := paths_nodup _ _ _

theorem endpoint_mem {X B : Int} {s : State} {m n : Nat}
    (ha : (B+1)%2=axisParity s) (hw : s.pos.1<X)
    (hex : Exposed s X B m n) (hend : (run s n).pos.1<X) (hf : Fresh X B m s.board) :
    column X B m (run s n).board ∈ language m :=
  (language_iff ..).2 (ballot ha hw hex hend hf)

theorem sizes :
    (language 4).length = 42 ∧ (language 5).length = 132 ∧
    (language 6).length = 429 ∧ (language 7).length = 1430 := by
  simp only [language,paths_length]
  decide +kernel

#print axioms language_iff
#print axioms language_nodup
#print axioms endpoint_mem
#print axioms sizes

end LangtonsAnt.ExposedColumn

