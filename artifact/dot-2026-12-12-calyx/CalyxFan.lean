import CalyxAbide

/-!
# A one-sided observer for legal local returns

A state carries a known final segment of the input. The observer
may discard arbitrarily much history, provided its transition
keeps a suffix or detects a bad return. No maximality or uniqueness
of the chosen suffix is needed.
-/
namespace LangtonsAnt.Pigment.Calyx
set_option maxHeartbeats 1000000

structure Net (ι : Type) where
  start : ι
  stamp : ι → Bool → List Bool
  go : ι → Bool → Option ι
  price : ι → Nat

namespace Net
variable {ι : Type} (t : Net ι) {xs : List Bool} {n : Nat}

def check (i : ι) (c b : Bool) : Bool :=
  let ys := t.stamp i c++[b]
  match t.go i (c != b) with
  | none => badEnd ys
  | some j => (ys.drop (ys.length-(t.stamp j b).length)) == t.stamp j b

def side (u : Option ι) (b : Bool) (F : ι → Bool → List (List Bool)) :=
  match u with
  | none => []
  | some j => (F j b).map (b::·)

def fans : Nat → ι → Bool → List (List Bool)
  | 0,_,_ => [[]]
  | k+1,i,c =>
    side (t.go i (c != false)) false (fans k) ++
    side (t.go i (c != true)) true (fans k)

def full : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 =>
    (t.fans k t.start false).map (false::·) ++
    (t.fans k t.start true).map (true::·)

theorem advance (i : ι) (c b : Bool) (a : t.check i c b=true)
    (h : Sound (t.stamp i c++b::xs)) :
    ∃ j, t.go i (c != b)=some j ∧ Sound (t.stamp j b++xs) := by
  rw [show t.stamp i c++b::xs=(t.stamp i c++[b])++xs by simp] at h
  unfold check at a
  dsimp only at a
  cases e : t.go i (c != b) with
  | none =>
    have v := sound_fail (sound_prefix h ⟨xs,rfl⟩)
    rw [e] at a
    exact (Bool.false_ne_true (v.symm.trans a)).elim
  | some j =>
    rw [e] at a
    have r := beq_iff_eq.mp a
    refine ⟨j,rfl,sound_suffix h ?_⟩
    rw [←r]
    exact ⟨_,by rw [←List.append_assoc,List.take_append_drop]⟩

theorem covered (ok : ∀ i c b, t.check i c b=true)
    (i : ι) (c : Bool) (h : Sound (t.stamp i c++xs)) :
    xs∈t.fans xs.length i c := by
  induction xs generalizing i c with
  | nil => exact List.mem_cons_self ..
  | cons b xs ih =>
    obtain ⟨j,e,r⟩ := t.advance _ _ _ (ok i c b) h
    have l := ih _ _ r
    rw [List.length_cons,fans,List.mem_append]
    cases b
    · left;rw [e,side];exact List.mem_map_of_mem l
    right;rw [e,side];exact List.mem_map_of_mem l

theorem captures (init : ∀ c, t.stamp t.start c=[c])
    (ok : ∀ i c b, t.check i c b=true) (h : Sound xs) (e : xs.length=n) :
    xs∈t.full n := by
  subst n
  cases xs with
  | nil => exact List.mem_cons_self ..
  | cons c xs =>
    have u := t.covered ok t.start c (xs:=xs) (by rw [init];exact h)
    rw [List.length_cons,full,List.mem_append]
    cases c
    · left;exact List.mem_map_of_mem u
    right;exact List.mem_map_of_mem u

#print axioms advance
#print axioms covered
#print axioms captures
end Net
end LangtonsAnt.Pigment.Calyx
