import BasinRibbon

/-! Certify a bank by contiguous slices, with no gap and no new semantic premise. -/
namespace LangtonsAnt.Basin.Ribbon

def covers (bank : Bank) (a : Int) (i n : Nat) :=
  ((bank.drop i).take n).all (accepts bank a)

variable {bank : Bank} {a : Int} {i j k : Nat}

theorem join (h : covers bank a i j=true) (g : covers bank a (i+j) k=true) :
    covers bank a i (j+k)=true := by
  unfold covers at *
  rw [List.take_add,List.all_append,h,List.drop_drop,g];rfl

theorem complete (he : bank.length=k) (hz : bank.contains (0,0)=true)
    (h : covers bank a 0 k=true) : Valid bank a=true := by
  subst k
  rw [Valid,hz,Bool.true_and]
  simpa [covers] using h

end LangtonsAnt.Basin.Ribbon
