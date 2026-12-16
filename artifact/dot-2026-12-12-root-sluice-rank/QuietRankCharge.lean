import QuietRankOptimal

/-!
# Summing disjoint hue charges and recovering a tail constraint

Each hue can choose a different threshold D. If r of its m
sites have radius at least D, this hue alone adds at least
r·max(0,D−2(m−r)−1) units beyond m² to the four-hue bill.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankArea
open RangePower.Root.Phase (Hue hue part total)
open HueArea (energy)
noncomputable section

def cost (s : State) (n : Nat) (xs : List Point) :=
  total (fun C => price s n (part C xs))

def fee (s : State) (n : Nat) (xs : List Point) (D : Nat) :=
  let r := size s n xs D
  r*premium xs.length r D

def bundle (s : State) (n : Nat) (xs : List Point) (d : Hue → Nat) :=
  total (fun C => fee s n (part C xs) (d C))

variable {s : State} {xs : List Point} {p : Point} {n D : Nat}

theorem class_bound (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) (C : Hue) :
    4*price s n (part C xs)≤volume s n (part C xs) :=
  bound ⟨hd.filter _,HueArea.same C xs,fun p hp => hb p (List.mem_filter.mp hp).1⟩

theorem four (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    4*cost s n xs≤volume s n xs := by
  have ht (C : Hue) := class_bound hd hb C
  rw [volume,←HueArea.partition]
  unfold cost total
  simp only [Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ht _) (ht _)) (ht _)) (ht _)

theorem depth_sum (s : State) (n : Nat) (xs : List Point) :
    total (fun C => moment s n (part C xs))=moment s n xs := by
  unfold total part moment
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨a,b,hp⟩ : ∃ a b, hue p=(a,b) := ⟨_,_,rfl⟩
    dsimp only at ih
    cases a <;> cases b <;> simp [hp] <;> omega

theorem spatial (hd : xs.Nodup) (s : State) (n : Nat) :
    moment s n xs≤cost s n xs := by
  have h (C : Hue) := moment_le (xs:=part C xs) (hd.filter _) s n
  rw [←depth_sum]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h _) (h _)) (h _)) (h _)

theorem augmented (hd : xs.Nodup) (s : State) (n : Nat) (d : Hue → Nat) :
    energy xs+bundle s n xs d≤cost s n xs := by
  have h (C : Hue) :
      (part C xs).length*(part C xs).length+fee s n (part C xs) (d C)≤
        price s n (part C xs) := gain (hd.filter _) s n (d C)
  have := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h (false,false)) (h (false,true)))
    (h (true,false))) (h (true,true))
  simp only [energy,bundle,cost,total]
  omega

theorem one (C : Hue) (f : Hue → Nat) : f C≤total f := by
  obtain ⟨a,b⟩ := C
  unfold total
  cases a <;> cases b <;> omega

theorem shifted (hd : xs.Nodup) (s : State) (n : Nat) (C : Hue) (D : Nat) :
    energy xs+fee s n (part C xs) D≤cost s n xs :=
  Nat.le_trans (Nat.add_le_add_left (one C (fun A => fee s n (part A xs) D)) _)
    (augmented hd s n (fun _ => D))

theorem energy_le (hd : xs.Nodup) (s : State) (n : Nat) :
    energy xs≤cost s n xs := by
  have := augmented hd s n (fun _ => 1)
  omega

theorem outlier (hd : xs.Nodup) (hp : p∈xs) (s : State) (n : Nat) :
    energy xs+radius s n p+1≤cost s n xs+2*(part (hue p) xs).length := by
  have ht : 1≤size s n (part (hue p) xs) (radius s n p) :=
    List.length_pos_iff.mpr (List.ne_nil_of_mem (a:=p) (member.mpr
      ⟨List.mem_filter.mpr ⟨hp,decide_eq_true rfl⟩,Nat.le_refl _⟩))
  have he : size s n (part (hue p) xs) (radius s n p)≤(part (hue p) xs).length :=
    List.length_filter_le _ _
  have hs := shifted hd s n (hue p) (radius s n p)
  unfold fee at hs
  dsimp only at hs
  have hu := Nat.mul_le_mul_right
    (premium (part (hue p) xs).length (size s n (part (hue p) xs) (radius s n p))
      (radius s n p)) ht
  rw [Nat.one_mul] at hu
  unfold premium at hs hu
  omega

end
end LangtonsAnt.BlackCountBound.Sluice.RankArea
