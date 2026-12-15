import BasinSprayStain

/-!
# Spoilers on a cyclic drift quotient

A black-first class can affect only the preceding min(9,d) column
residues, including its own, when the east displacement is d.
Even when d<9 a class is never debited twice for the same residue.
-/
namespace LangtonsAnt.Basin.Spray

def width (v : Point) := min 9 v.1.natAbs

def coupons (D : List Point) (v : Point) := D.flatMap fun p =>
  (List.range (width v)).map fun j : Nat => ((p.1-j)%v.1,p.2)

def chargedLabels (s : State) (P : Nat) (v : Point) (a : Nat) :=
  labels s P v ++ copies (coupons (stains s P v) v) a

variable {s : State} {P r k : Nat} {X : Int} {v p : Point} {D : List Point}

theorem coupon_count (D : List Point) (v : Point) :
    (coupons D v).length=width v*D.length := by
  induction D with
  | nil => rfl
  | cons p D ih =>
    unfold coupons at *
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,List.length_cons,
      Nat.mul_succ,Nat.add_comm]

theorem charged_size (s : State) (P a : Nat) (v : Point) :
    (chargedLabels s P v a).length=(rankZeroReps P (readColor s)).length+
      a*width v*(dark P (readColor s)).length := by
  rw [chargedLabels,List.length_append,copies_size,coupon_count,labels,List.length_map,stains,
    List.length_map,Nat.mul_assoc]

theorem charged_bill (s : State) (P a : Nat) (v : Point) (c : Int) :
    bill (chargedLabels s P v a) c=bill (labels s P v) c+
      a*bill (coupons (stains s P v) v) c := by
  rw [chargedLabels,bill_append,copies_bill]

theorem redeem (hv : 0<v.1) (hx : X≤p.1) (hx' : p.1<X+9)
    (hd : phaseLabel v p∈D) : 1≤bill (coupons D v) (X%v.1) := by
  let j := ((p.1-X)%v.1).toNat
  have hl := Int.emod_nonneg (p.1-X) (by omega : v.1≠0)
  have hu := Int.emod_lt_of_pos (p.1-X) hv
  have hj : j<width v := by
    unfold j width
    by_cases hh : p.1-X<v.1
    · rw [Int.emod_eq_of_lt (by omega) hh];omega
    · omega
  have he : ((phaseLabel v p).1-j)%v.1=X%v.1 := by
    simp only [phaseLabel,j,Int.toNat_of_nonneg hl]
    rw [Int.emod_sub_emod,Int.sub_emod_emod,show p.1-(p.1-X)=X by omega]
  apply at_least (L:=coupons D v) _ [(phaseLabel v p).2] (by simp)
  intro y hy
  obtain rfl : y=(phaseLabel v p).2 := by simpa using hy
  exact List.mem_flatMap.mpr ⟨_,hd,List.mem_map.mpr
    ⟨j,List.mem_range.mpr hj,Prod.ext he rfl⟩⟩

theorem spoiled (h : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1)
    (hg : ∀ i, i<2*P*P → (run s i).pos.1<X) (ht : Taint s X r) :
    1≤bill (coupons (stains s P v) v) (X%v.1) := by
  obtain ⟨i,_,hl,hu,hb⟩ := ht
  exact redeem hv hl hu (late_stain h hp hg hl hb)

theorem encode {b : State} (hv : 0<v.1)
    (ht : ∀ y, Hit b r X y → phaseLabel v (X,y)∈D)
    (hk : ∃ ys : List Int, ys.Nodup ∧ ys.length=k ∧ ∀ y∈ys, Hit b r X y) :
    k≤bill D (X%v.1) := by
  obtain ⟨ys,hn,hl,hh⟩ := hk
  have heq : (ys.map fun y => v.1*y-v.2*X).length=k := by rw [List.length_map,hl]
  rw [←heq]
  apply at_least _ _ (distinct hv X ys hn)
  intro a ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
  exact ht _ (hh _ hy)

theorem two_cells (hs : s.pos.1<X) (he : X+9≤(run s r).pos.1) :
    ∃ ys : List Int, ys.Nodup ∧ ys.length=2 ∧ ∀ y∈ys, Hit s r X y := by
  obtain ⟨i,hi,hc⟩ := crossing hs (by omega : X≤(run s r).pos.1)
  have hi' : i<r := by
    have hx := hc.1
    by_cases h : i=r
    · rw [h] at hx; omega
    · omega
  let y := (run s i).pos.2
  have h0 : Hit s r X y := ⟨i,hi',Prod.ext hc.1 rfl⟩
  obtain ⟨z,hz,hne⟩ : ∃ z, Hit s r X z ∧ z≠y := by
    rcases partner hs he h0 with hl|hr
    · exact ⟨_,hl,by omega⟩
    · exact ⟨_,hr,by omega⟩
  refine ⟨[z,y],by simp [hne],rfl,?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl|hw
  · exact hz
  · rw [List.mem_singleton.mp hw];exact h0

end LangtonsAnt.Basin.Spray
