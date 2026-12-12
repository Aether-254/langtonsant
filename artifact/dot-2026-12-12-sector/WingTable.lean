import WingMachine

/-! The two closed sets of west masks, of sizes 264 and 184. -/
namespace LangtonsAnt.Oblique.Wing
open WhiteBarrier
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

def eastLL : MaskTree :=
  .fork 0x600072 (
  .fork 0x18001e (
  .fork 0x5a (
  .leaf [0x0, 0x6, 0x12, 0x18, 0x1e, 0x42, 0x48, 0x4e]) (
  .leaf [0x5a, 0x60, 0x66, 0x72, 0x78, 0x7e, 0x180006, 0x180012])) (
  .fork 0x48004e (
  .leaf [0x18001e, 0x180042, 0x18004e, 0x18005a, 0x180066, 0x180072, 0x18007e, 0x480042]) (
  .fork 0x60001e (
  .leaf [0x48004e, 0x48005a, 0x600012, 0x600018]) (
  .leaf [0x60001e, 0x600042, 0x600048, 0x60004e, 0x60005a])))) (
  .fork 0x1800072 (
  .fork 0x780072 (
  .leaf [0x600072, 0x600078, 0x60007e, 0x780012, 0x78001e, 0x780042, 0x78004e, 0x78005a]) (
  .leaf [0x780072, 0x78007e, 0x1800042, 0x1800048, 0x180004e, 0x180005a, 0x1800060, 0x1800066])) (
  .fork 0x198007e (
  .leaf [0x1800072, 0x1800078, 0x180007e, 0x1980042, 0x198004e, 0x198005a, 0x1980066, 0x1980072]) (
  .fork 0x1e00042 (
  .leaf [0x198007e, 0x1c80042, 0x1c8004e, 0x1c8005a]) (
  .leaf [0x1e00042, 0x1e00048, 0x1e0004e, 0x1e0005a, 0x1e00072]))))
def eastLR : MaskTree :=
  .fork 0x1e001080042 (
  .fork 0x600198004e (
  .fork 0x600018004e (
  .leaf [0x1e00078, 0x1e0007e, 0x1f80042, 0x1f8004e, 0x1f8005a, 0x1f80072, 0x1f8007e, 0x6000180042]) (
  .leaf [0x600018004e, 0x600018005a, 0x6000480012, 0x6000480042, 0x600048005a, 0x6000480072, 0x600078005a, 0x6001980042])) (
  .fork 0x1800108005a (
  .leaf [0x600198004e, 0x600198005a, 0x6001c80042, 0x6001c8005a, 0x6001c80072, 0x6001f8005a, 0x18001080042, 0x1800108004e]) (
  .fork 0x1800120005a (
  .leaf [0x1800108005a, 0x18001200042, 0x18001200048, 0x1800120004e]) (
  .leaf [0x1800120005a, 0x18001380042, 0x1800138004e, 0x1800138005a, 0x1800168005a])))) (
  .fork 0x18000600168005a (
  .fork 0x18000600168001e (
  .leaf [0x1e001080042, 0x1e00108005a, 0x1e00168005a, 0x180006001680000, 0x180006001680006, 0x18000600168000c, 0x180006001680012, 0x180006001680018]) (
  .leaf [0x18000600168001e, 0x180006001680024, 0x180006001680030, 0x180006001680036, 0x18000600168003c, 0x180006001680042, 0x180006001680048, 0x18000600168004e])) (
  .fork 0x180012000480006 (
  .leaf [0x18000600168005a, 0x180006001680060, 0x180006001680066, 0x18000600168006c, 0x180006001680072, 0x180006001680078, 0x18000600168007e, 0x180012000480000]) (
  .fork 0x18001200048001e (
  .leaf [0x180012000480006, 0x18001200048000c, 0x180012000480012, 0x180012000480018]) (
  .leaf [0x18001200048001e, 0x180012000480024, 0x180012000480030, 0x180012000480036, 0x18001200048003c]))))
def eastL : MaskTree := .fork 0x1e00078 eastLL eastLR
def eastRL : MaskTree :=
  .fork 0x18001e00168005a (
  .fork 0x180012001c8006c (
  .fork 0x180012000480078 (
  .leaf [0x180012000480042, 0x180012000480048, 0x18001200048004e, 0x18001200048005a, 0x180012000480060, 0x180012000480066, 0x18001200048006c, 0x180012000480072]) (
  .leaf [0x180012000480078, 0x18001200048007e, 0x180012001c80042, 0x180012001c80048, 0x180012001c8004e, 0x180012001c8005a, 0x180012001c80060, 0x180012001c80066])) (
  .fork 0x18001e001680018 (
  .leaf [0x180012001c8006c, 0x180012001c80072, 0x180012001c80078, 0x180012001c8007e, 0x18001e001680000, 0x18001e001680006, 0x18001e00168000c, 0x18001e001680012]) (
  .fork 0x18001e001680036 (
  .leaf [0x18001e001680018, 0x18001e00168001e, 0x18001e001680024, 0x18001e001680030]) (
  .leaf [0x18001e001680036, 0x18001e00168003c, 0x18001e001680042, 0x18001e001680048, 0x18001e00168004e])))) (
  .fork 0x1800120004801a4004e (
  .fork 0x180012000480018005a (
  .leaf [0x18001e00168005a, 0x18001e001680060, 0x18001e001680066, 0x18001e00168006c, 0x18001e001680072, 0x18001e001680078, 0x18001e00168007e, 0x1800120004800180042]) (
  .leaf [0x180012000480018005a, 0x1800120004800240042, 0x180012000480024004e, 0x180012000480024005a, 0x180012000480078005a, 0x1800120004801980042, 0x180012000480198005a, 0x1800120004801a40042])) (
  .fork 0x1800060016800240154001e (
  .leaf [0x1800120004801a4004e, 0x1800120004801a4005a, 0x1800120004801f8005a, 0x18000600168002401540000, 0x18000600168002401540006, 0x1800060016800240154000c, 0x18000600168002401540012, 0x18000600168002401540018]) (
  .fork 0x1800060016800240154005a (
  .leaf [0x1800060016800240154001e, 0x18000600168002401540042, 0x18000600168002401540048, 0x1800060016800240154004e]) (
  .leaf [0x1800060016800240154005a, 0x18000600168002401540060, 0x18000600168002401540066, 0x1800060016800240154006c, 0x18000600168002401540072]))))
def eastRR : MaskTree :=
  .fork 0x18001e00168002401540048 (
  .fork 0x1800060016801a401540060 (
  .fork 0x1800060016801a40154000c (
  .leaf [0x18000600168002401540078, 0x1800060016800240154007e, 0x18000600168003c01540012, 0x18000600168003c01540042, 0x18000600168003c0154005a, 0x18000600168003c01540072, 0x1800060016801a401540000, 0x1800060016801a401540006]) (
  .leaf [0x1800060016801a40154000c, 0x1800060016801a401540012, 0x1800060016801a401540018, 0x1800060016801a40154001e, 0x1800060016801a401540042, 0x1800060016801a401540048, 0x1800060016801a40154004e, 0x1800060016801a40154005a])) (
  .fork 0x1800060016801bc0154005a (
  .leaf [0x1800060016801a401540060, 0x1800060016801a401540066, 0x1800060016801a40154006c, 0x1800060016801a401540072, 0x1800060016801a401540078, 0x1800060016801a40154007e, 0x1800060016801bc01540012, 0x1800060016801bc01540042]) (
  .fork 0x18001e0016800240154000c (
  .leaf [0x1800060016801bc0154005a, 0x1800060016801bc01540072, 0x18001e00168002401540000, 0x18001e00168002401540006]) (
  .leaf [0x18001e0016800240154000c, 0x18001e00168002401540012, 0x18001e00168002401540018, 0x18001e0016800240154001e, 0x18001e00168002401540042])))) (
  .fork 0x18001e0016801a401540012 (
  .fork 0x18001e0016800240154007e (
  .leaf [0x18001e00168002401540048, 0x18001e0016800240154004e, 0x18001e0016800240154005a, 0x18001e00168002401540060, 0x18001e00168002401540066, 0x18001e0016800240154006c, 0x18001e00168002401540072, 0x18001e00168002401540078]) (
  .leaf [0x18001e0016800240154007e, 0x18001e00168003c01540012, 0x18001e00168003c01540042, 0x18001e00168003c0154005a, 0x18001e00168003c01540072, 0x18001e0016801a401540000, 0x18001e0016801a401540006, 0x18001e0016801a40154000c])) (
  .fork 0x18001e0016801a401540066 (
  .leaf [0x18001e0016801a401540012, 0x18001e0016801a401540018, 0x18001e0016801a40154001e, 0x18001e0016801a401540042, 0x18001e0016801a401540048, 0x18001e0016801a40154004e, 0x18001e0016801a40154005a, 0x18001e0016801a401540060]) (
  .fork 0x18001e0016801a40154007e (
  .leaf [0x18001e0016801a401540066, 0x18001e0016801a40154006c, 0x18001e0016801a401540072, 0x18001e0016801a401540078]) (
  .leaf [0x18001e0016801a40154007e, 0x18001e0016801bc01540012, 0x18001e0016801bc01540042, 0x18001e0016801bc0154005a, 0x18001e0016801bc01540072]))))
def eastR : MaskTree := .fork 0x18000600168002401540078 eastRL eastRR
def east : MaskTree := .fork 0x180012000480042 eastL eastR

theorem ok_eastLL : eastLL.all (valid false east) = true :=
  by decide +kernel
theorem ok_eastLR : eastLR.all (valid false east) = true :=
  by decide +kernel
theorem ok_eastL : eastL.all (valid false east) = true :=
  MaskTree.all_fork 0x1e00078 ok_eastLL ok_eastLR
theorem ok_eastRL : eastRL.all (valid false east) = true :=
  by decide +kernel
theorem ok_eastRR : eastRR.all (valid false east) = true :=
  by decide +kernel
theorem ok_eastR : eastR.all (valid false east) = true :=
  MaskTree.all_fork 0x18000600168002401540078 ok_eastRL ok_eastRR
theorem ok_east : east.all (valid false east) = true :=
  MaskTree.all_fork 0x180012000480042 ok_eastL ok_eastR

def southLL : MaskTree :=
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bff93 (
  .fork 0xfffffffffffffffffffffffffffffffffffffffffcfffdbffdbfff3fff7b (
  .fork 0xfffffffffffffffffffffffffffffffffffffffffcfffdbffdbffedfff7b (
  .leaf [0xfffffffffffffffffffffffffffffffffffffffffcfffdbffdbffed3ff1b, 0xfffffffffffffffffffffffffffffffffffffffffcfffdbffdbffed3ff4b, 0xfffffffffffffffffffffffffffffffffffffffffcfffdbffdbffed3ff7b, 0xfffffffffffffffffffffffffffffffffffffffffcfffdbffdbffedfff1b, 0xfffffffffffffffffffffffffffffffffffffffffcfffdbffdbffedfff4b]) (
  .leaf [0xfffffffffffffffffffffffffffffffffffffffffcfffdbffdbffedfff7b, 0xfffffffffffffffffffffffffffffffffffffffffcfffdbffdbfff03ff4b, 0xfffffffffffffffffffffffffffffffffffffffffcfffdbffdbfff0fff4b, 0xfffffffffffffffffffffffffffffffffffffffffcfffdbffdbfff33ff4b, 0xfffffffffffffffffffffffffffffffffffffffffcfffdbffdbfff33ff7b, 0xfffffffffffffffffffffffffffffffffffffffffcfffdbffdbfff3fff4b])) (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bff3f (
  .leaf [0xfffffffffffffffffffffffffffffffffffffffffcfffdbffdbfff3fff7b, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bff03, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bff0f, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bff1b, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bff27, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bff33]) (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bff3f, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bff4b, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bff63, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bff6f, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bff7b, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bff87]))) (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bff1b (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bffdb (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bff93, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bff9f, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bffb7, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bffc3, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bffcf]) (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bffdb, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bffe7, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bfff3, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4bffff, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bff03, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bff0f])) (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bff6f (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bff1b, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bff27, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bff33, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bff3f, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bff4b, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bff63]) (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bff6f, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bff7b, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bff87, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bff93, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bff9f, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bffb7])))
def southLR : MaskTree :=
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fff63 (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff63ff7b (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bffff (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bffc3, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bffcf, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bffdb, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bffe7, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bfff3]) (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bffff, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff63ff03, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff63ff1b, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff63ff33, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff63ff4b, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff63ff63])) (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fff0f (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff63ff7b, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff63ff93, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff63ffc3, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff63ffdb, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff63fff3, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fff03]) (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fff0f, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fff1b, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fff27, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fff33, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fff3f, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fff4b]))) (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6ffff3 (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fff9f (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fff63, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fff6f, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fff7b, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fff87, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fff93]) (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fff9f, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fffb7, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fffc3, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fffcf, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fffdb, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fffe7])) (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4b (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6ffff3, 0xffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6fffff, 0xffffffffffffffffffffffffffffffffffffffffffffffffff0fff4bff4b, 0xffffffffffffffffffffffffffffffffffffffffffffffffff0fff7bff4b, 0xffffffffffffffffffffffffffffffffffffffffffffffffff0fff7bff7b, 0xffffffffffffffffffffffffffffffffffffffffffffffffff3fff03ff4b]) (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffffffff3fff0fff4b, 0xffffffffffffffffffffffffffffffffffffffffffffffffff3fff33ff1b, 0xffffffffffffffffffffffffffffffffffffffffffffffffff3fff33ff4b, 0xffffffffffffffffffffffffffffffffffffffffffffffffff3fff33ff7b, 0xffffffffffffffffffffffffffffffffffffffffffffffffff3fff3fff1b, 0xffffffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4b])))
def southL : MaskTree := .fork 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bffc3 southLL southLR
def southRL : MaskTree :=
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff03ff7b (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffffffffcfff4bff4b (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffffffff3fff6fff63 (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffffffff3fff3fff7b, 0xffffffffffffffffffffffffffffffffffffffffffffffffff3fff63ff4b, 0xffffffffffffffffffffffffffffffffffffffffffffffffff3fff63ff63, 0xffffffffffffffffffffffffffffffffffffffffffffffffff3fff63ff7b, 0xffffffffffffffffffffffffffffffffffffffffffffffffff3fff6fff4b]) (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffffffff3fff6fff63, 0xffffffffffffffffffffffffffffffffffffffffffffffffff3fff6fff6f, 0xffffffffffffffffffffffffffffffffffffffffffffffffff3fff6fff7b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffcfff1bff1b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffcfff1bff4b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffcfff1bff7b])) (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffffffffcfffdbff7b (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffffffffcfff4bff4b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffcfff7bff1b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffcfff7bff4b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffcfff7bff7b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffcfffdbff1b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffcfffdbff4b]) (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffffffffcfffdbff7b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffcfffdbffdb, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff03ff03, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff03ff1b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff03ff4b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff03ff63]))) (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff33ff4b (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff0fff63 (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffffffffffff03ff7b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff0fff03, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff0fff0f, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff0fff1b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff0fff4b]) (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffffffffffff0fff63, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff0fff6f, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff0fff7b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff33ff03, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff33ff1b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff33ff33])) (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff3fff33 (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffffffffffff33ff4b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff33ff63, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff33ff7b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff3fff03, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff3fff0f, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff3fff1b]) (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffffffffffff3fff33, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff3fff3f, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff3fff4b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff3fff63, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff3fff6f, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff3fff7b])))
def southRR : MaskTree :=
  .fork 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff3ff03 (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffc3ffc3 (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff6fff7b (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffffffffffff63ff1b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff63ff4b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff63ff7b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff6fff1b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff6fff4b]) (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffffffffffff6fff7b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffc3ff03, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffc3ff1b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffc3ff4b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffc3ff63, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffc3ff7b])) (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffcfff63 (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffc3ffc3, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffc3ffdb, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffcfff03, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffcfff0f, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffcfff1b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffcfff4b]) (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffcfff63, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffcfff6f, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffcfff7b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffcfffc3, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffcfffcf, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffcfffdb]))) (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1b (
  .fork 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff3ff7b (
  .leaf [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff3ff03, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff3ff1b, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff3ff33, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff3ff4b, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff3ff63]) (
  .leaf [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff3ff7b, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffc3, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffdb, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff3fff3, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff03, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0f])) (
  .fork 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7b (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff33, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3f, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff63, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6f]) (
  .leaf [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7b, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc3, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcf, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff])))
def southR : MaskTree := .fork 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff63ff1b southRL southRR
def south : MaskTree := .fork 0xffffffffffffffffffffffffffffffffffffffffffffffffff3fff3fff7b southL southR

theorem ok_southLL : southLL.all (valid true south) = true :=
  by decide +kernel
theorem ok_southLR : southLR.all (valid true south) = true :=
  by decide +kernel
theorem ok_southL : southL.all (valid true south) = true :=
  MaskTree.all_fork 0xffffffffffffffffffffffffffffffffffffffffffffff3fff3fff4bffc3 ok_southLL ok_southLR
theorem ok_southRL : southRL.all (valid true south) = true :=
  by decide +kernel
theorem ok_southRR : southRR.all (valid true south) = true :=
  by decide +kernel
theorem ok_southR : southR.all (valid true south) = true :=
  MaskTree.all_fork 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff63ff1b ok_southRL ok_southRR
theorem ok_south : south.all (valid true south) = true :=
  MaskTree.all_fork 0xffffffffffffffffffffffffffffffffffffffffffffffffff3fff3fff7b ok_southL ok_southR


theorem certified (o : Bool) : ∃ good, Safe o good := by
  cases o with
  | false => exact ⟨_,safe_of_tree (by decide +kernel) ok_east⟩
  | true => exact ⟨_,safe_of_tree (by decide +kernel) ok_south⟩

end LangtonsAnt.Oblique.Wing
