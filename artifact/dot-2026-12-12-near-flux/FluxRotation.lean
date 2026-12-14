import FluxCover

/-!
# All signed directions, no primitivity assumption
-/

namespace LangtonsAnt.NearAxis.Flux
open Mouth.Pocket.Ten (trace rangeSize)
open Mouth.Pocket.Ten.Track (seen seen_nodup seen_mem)

variable {a b L U : Int} {s : State} {n : Nat}

private theorem by_sign (ha : 0<(a.natAbs:Int)) (hw : U-L<bound a.natAbs b)
    (leaks seeds : List Point)
    (he : ∀ i, i<n → (level a b (trace s i)<L ∨ U<level a b (trace s i)) → trace s i∈leaks)
    (hi : ∀ i, i<n → L≤level a b (trace s i) → level a b (trace s i)≤U →
      s.board (trace s i)=true → trace s i∈seeds) :
    rangeSize s n ≤ factor a.natAbs b*(leaks.length+seeds.length+2)+33+leaks.length := by
  by_cases hp : 0<a
  · have heq := Int.natAbs_of_nonneg (Int.le_of_lt hp)
    rw [heq] at hw ⊢
    exact range_cover hp hw leaks seeds he hi
  have heq : (a.natAbs:Int)= -a := by omega
  rw [heq] at ha hw ⊢
  rw [show factor (-a) b=factor (-a) (-b) by simp [factor,reach]]
  apply range_cover (L:=-U) (U:=-L) ha (by
    rw [show bound (-a) (-b)=bound (-a) b by simp [bound]]
    omega) leaks seeds
  · intro i hit hp'
    apply he i hit
    simp only [level,Int.neg_mul] at hp' ⊢
    omega
  · intro i hit hl hu hb
    apply hi i hit _ _ hb <;> simp only [level,Int.neg_mul] at hl hu ⊢ <;> omega

private theorem rotated_size (s : State) (n : Nat) :
    rangeSize s n ≤ rangeSize (rotateState .east s) n := by
  have hsub : seen (trace s) n ⊆
      (seen (trace (rotateState .east s)) n).map (rotatePoint .west) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := seen_mem.mp hp
    refine List.mem_map.mpr ⟨_,seen_mem.mpr ⟨i,hi,rfl⟩,?_⟩
    unfold trace
    rw [rotate_run]
    simp [rotatePoint,rotateState]
  have := (seen_nodup _ _).length_le_of_subset hsub
  rw [List.length_map] at this
  exact this

def major (a b : Int) : Int := max (a.natAbs:Int) b.natAbs
def minor (a b : Int) : Int := min (a.natAbs:Int) b.natAbs

/-- Total coefficient on exterior cells is one more than this number. -/
def price (a b : Int) : Nat := factor (major a b) (minor a b)

theorem arbitrary_cover (h : 0<major a b) (hw : U-L<envelope (major a b) (minor a b))
    (leaks seeds : List Point)
    (he : ∀ i, i<n → (level a b (trace s i)<L ∨ U<level a b (trace s i)) → trace s i∈leaks)
    (hi : ∀ i, i<n → L≤level a b (trace s i) → level a b (trace s i)≤U →
      s.board (trace s i)=true → trace s i∈seeds) :
    rangeSize s n ≤ price a b*(leaks.length+seeds.length+2)+33+leaks.length := by
  unfold price major minor at *
  by_cases hx : (b.natAbs:Int)≤a.natAbs
  · rw [Int.max_eq_left hx] at h
    rw [Int.max_eq_left hx,Int.min_eq_right hx] at hw ⊢
    rw [show factor a.natAbs b.natAbs=factor a.natAbs b by simp [factor,reach]]
    apply by_sign (a:=a) (b:=b) (L:=L) (U:=U) h _ leaks seeds he hi
    simp only [envelope] at hw
    simp only [bound,cost]
    omega
  have hx' : (a.natAbs:Int)≤b.natAbs := by omega
  rw [Int.max_eq_right hx'] at h
  rw [Int.max_eq_right hx',Int.min_eq_left hx'] at hw ⊢
  have hbound : U-L<bound b.natAbs (-a) := by
    simp only [envelope] at hw
    simp only [bound,cost,Int.natAbs_neg]
    omega
  have hr : ∀ i, trace (rotateState .east s) i=rotatePoint .east (trace s i) := by
    intro i
    unfold trace
    rw [rotate_run]
    rfl
  have ht : ∀ i, level b (-a) (trace (rotateState .east s) i)=level a b (trace s i) := by
    intro i
    rw [hr]
    simp only [level,rotatePoint,Int.neg_mul,Int.mul_neg,Int.neg_neg]
    omega
  have hh := by_sign h hbound (leaks.map (rotatePoint .east)) (seeds.map (rotatePoint .east))
    (s:=rotateState .east s) (n:=n) (by
      intro i hit hp
      rw [ht] at hp
      exact List.mem_map.mpr ⟨trace s i,he i hit hp,(hr i).symm⟩)
    (by
      intro i hit hl hu hb
      rw [ht] at hl hu
      rw [hr] at hb
      have hb' : s.board (trace s i)=true := by
        simpa [rotateState,rotatePoint,inverseRotation] using hb
      exact List.mem_map.mpr ⟨trace s i,hi i hit hl hu hb',(hr i).symm⟩)
  rw [List.length_map,List.length_map] at hh
  rw [show factor b.natAbs a.natAbs=factor b.natAbs (-a) by simp [factor,reach]]
  exact Nat.le_trans (rotated_size s n) hh

theorem adaptive_bound (s : State) (n : Nat)
    (h : 0<major a b) (hw : U-L<envelope (major a b) (minor a b)) :
    rangeSize s n ≤ price a b*((exterior a b L U s n).length+(ink a b L U s n).length+2)
      +33+(exterior a b L U s n).length := by
  apply arbitrary_cover h hw
  · intro i hit he
    exact List.mem_filter.mpr ⟨seen_mem.mpr ⟨i,hit,rfl⟩,decide_eq_true he⟩
  · intro i hit hl hu hb
    exact List.mem_filter.mpr ⟨seen_mem.mpr ⟨i,hit,rfl⟩,decide_eq_true ⟨hl,hu,hb⟩⟩

end LangtonsAnt.NearAxis.Flux
