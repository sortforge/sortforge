module

public import SubtreeBudgetNegLog

/-!
# `SubtreeBudgetCert`: Kernel-Checked 723-Cell Quadtree Certificate for Lemma `dual`

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Verifies the 15 dyadic strips `[2^-i, 2^(1-i)] × [0, 1]` (`2 ≤ i ≤ 16`) covering
`[2^-16, 1/2] × [0, 1]` using `decide +kernel` at grid `S_grid = 2^30`, log scale `U_scale = 2^28`.
-/

@[expose] public section

namespace SubtreeBudgetCert

open SubtreeBudgetNegLog

def M_wt : Nat := 1000000

inductive CellTree where
  | leaf (a b : Nat)
  | split (c00 c01 c10 c11 : CellTree)
  deriving Repr

def weightsOk (a b : Nat) : Bool :=
  let x := (M_wt + a) ^ 9
  let y := (M_wt + b) ^ 9
  decide (M_wt ^ 9 * (x + y) * 625 ^ 10 ≤ 2 * 587 ^ 10 * x * y)

def entropyLo (x : Nat) : Int :=
  (x : Int) * (negLog x).1 + ((S_grid - x : Nat) : Int) * (negLog (S_grid - x)).1

def tangentWith (x c : Nat) (nlcHi : Int) : Int :=
  (x : Int) * (nlcHi - (U_scale : Int)) + (c : Int) * (U_scale : Int)

def squareLin (x c : Nat) : Int :=
  (c : Int) * (2 * (x : Int) - (c : Int))

def checkVertex (p d pc dc a b : Nat) (entP nl_lc nl_slc nl_rc nl_src nl_dc : Int) : Bool :=
  let l := p - d
  let r := p + d
  let lc := pc - dc
  let rc := pc + dc
  let slc := S_grid - lc
  let src := S_grid - rc
  let t_l := tangentWith l lc nl_lc
  let t_sl := tangentWith (S_grid - l) slc nl_slc
  let t_r := tangentWith r rc nl_rc
  let t_sr := tangentWith (S_grid - r) src nl_src
  let t_d := tangentWith d dc nl_dc
  let joint := t_l + t_sr + 2 * t_d
  let ent := 24 * (M_wt : Int) * entP - 7 * (M_wt : Int) * joint
    - (5 * (M_wt : Int) + 12 * (a : Int)) * (t_l + t_sl)
    - (5 * (M_wt : Int) + 12 * (b : Int)) * (t_r + t_sr)
  let poly := 20 * (M_wt : Int) * squareLin d dc
    + 10 * (a : Int) * (squareLin l lc - (S_grid : Int) * (l : Int))
    + 10 * (b : Int) * (squareLin r rc - (S_grid : Int) * (r : Int))
  decide (0 < ent * (S_grid : Int) + poly * (U_scale : Int))

def checkLeaf (p0 p1 z0 z1 a b : Nat) : Bool :=
  if !weightsOk a b then false
  else if (p0 + p1) % 2 != 0 || (z0 + z1) % 2 != 0 then false
  else
    let pc := (p0 + p1) / 2
    let zc := (z0 + z1) / 2
    if (pc * zc) % S_grid != 0 || (p0 * z0) % S_grid != 0 || (p0 * z1) % S_grid != 0 ||
       (p1 * z0) % S_grid != 0 || (p1 * z1) % S_grid != 0 then false
    else
      let dc := (pc * zc) / S_grid
      if !(0 < dc && dc < pc && pc + dc < S_grid && 0 < p0 && p1 < S_grid) then false
      else
        let ent0 := entropyLo p0
        let ent1 := entropyLo p1
        let lc := pc - dc
        let rc := pc + dc
        let nl_lc := (negLog lc).2
        let nl_slc := (negLog (S_grid - lc)).2
        let nl_rc := (negLog rc).2
        let nl_src := (negLog (S_grid - rc)).2
        let nl_dc := (negLog dc).2
        checkVertex p0 ((p0 * z0) / S_grid) pc dc a b ent0 nl_lc nl_slc nl_rc nl_src nl_dc &&
        checkVertex p0 ((p0 * z1) / S_grid) pc dc a b ent0 nl_lc nl_slc nl_rc nl_src nl_dc &&
        checkVertex p1 ((p1 * z0) / S_grid) pc dc a b ent1 nl_lc nl_slc nl_rc nl_src nl_dc &&
        checkVertex p1 ((p1 * z1) / S_grid) pc dc a b ent1 nl_lc nl_slc nl_rc nl_src nl_dc

def checkTree (p0 p1 z0 z1 : Nat) : CellTree → Bool
  | .leaf a b => checkLeaf p0 p1 z0 z1 a b
  | .split c00 c01 c10 c11 =>
      if (p0 + p1) % 2 != 0 || (z0 + z1) % 2 != 0 then false
      else
        let pc := (p0 + p1) / 2
        let zc := (z0 + z1) / 2
        checkTree p0 pc z0 zc c00 &&
        checkTree p0 pc zc z1 c01 &&
        checkTree pc p1 z0 zc c10 &&
        checkTree pc p1 zc z1 c11

def stripTree2 : CellTree := (.split (.split (.split (.leaf 75500 68965) (.leaf 82750 62564) (.leaf 75250 69201) (.leaf 81750 63400)) (.split (.split (.leaf 89750 57092) (.leaf 94250 53889) (.leaf 88500 58023) (.leaf 93250 54581)) (.split (.split (.leaf 98750 50904) (.leaf 101250 49332) (.leaf 98000 51387) (.leaf 100750 49642)) (.split (.leaf 104250 47522) (.leaf 107750 45508) (.leaf 103750 47818) (.leaf 106750 46073)) (.split (.leaf 97250 51876) (.leaf 99750 50268) (.leaf 96750 52205) (.leaf 99500 50426)) (.split (.leaf 102750 48417) (.leaf 106000 46502) (.leaf 102000 48872) (.leaf 105250 46936))) (.split (.leaf 88000 58401) (.leaf 92250 55284) (.leaf 87250 58974) (.leaf 91000 56179)) (.split (.split (.leaf 96250 52537) (.leaf 98750 50904) (.leaf 95500 53039) (.leaf 98000 51387)) (.split (.leaf 101250 49332) (.leaf 104250 47522) (.leaf 100750 49642) (.leaf 103500 47967)) (.leaf 95500 53039) (.split (.leaf 99750 50268) (.leaf 102500 48568) (.leaf 99000 50744) (.leaf 101500 49178)))) (.split (.leaf 75000 69438) (.leaf 80750 64250) (.leaf 74500 69915) (.leaf 79500 65333)) (.split (.split (.leaf 86250 59749) (.split (.leaf 89250 57462) (.leaf 91500 55819) (.leaf 88500 58023) (.leaf 90750 56360)) (.leaf 85250 60536) (.split (.leaf 88000 58401) (.leaf 90000 56908) (.leaf 87500 58782) (.leaf 89250 57462))) (.split (.leaf 94250 53889) (.leaf 99000 50744) (.split (.leaf 92250 55284) (.leaf 94250 53889) (.leaf 91500 55819) (.leaf 93250 54581)) (.leaf 97250 51876)) (.split (.leaf 84250 61337) (.split (.leaf 86750 59360) (.leaf 88500 58023) (.leaf 86500 59554) (.leaf 88000 58401)) (.leaf 83250 62152) (.split (.leaf 85750 60141) (.leaf 87500 58782) (.leaf 85000 60735) (.leaf 86750 59360))) (.split (.split (.leaf 90750 56360) (.leaf 92750 54931) (.leaf 89750 57092) (.leaf 91750 55640)) (.leaf 95500 53039) (.split (.leaf 89250 57462) (.leaf 90750 56360) (.leaf 88500 58023) (.leaf 90000 56908)) (.leaf 93500 54407)))) (.split (.split (.split (.leaf 112250 43064) (.leaf 120500 38962) (.leaf 110750 43861) (.leaf 118000 40156)) (.leaf 134500 32955) (.split (.leaf 108500 45090) (.leaf 116250 41017) (.leaf 106750 46073) (.leaf 114000 42154)) (.leaf 128750 35291)) (.leaf 193000 16400) (.split (.leaf 106750 46073) (.leaf 123000 37807) (.leaf 101500 49178) (.leaf 116250 41017)) (.leaf 172750 20949)) (.split (.split (.leaf 74000 70396) (.leaf 78000 66665) (.leaf 73750 70638) (.leaf 76500 68033)) (.split (.split (.leaf 82250 62980) (.leaf 85000 60735) (.leaf 81000 64036) (.leaf 83500 61947)) (.split (.split (.leaf 87500 58782) (.leaf 89250 57462) (.leaf 86750 59360) (.leaf 88500 58023)) (.leaf 91500 55819) (.leaf 86250 59749) (.leaf 89250 57462)) (.split (.split (.leaf 79500 65333) (.leaf 80750 64250) (.leaf 79250 65553) (.leaf 80000 64897)) (.leaf 81750 63400) (.split (.leaf 78500 66217) (.leaf 79500 65333) (.leaf 78000 66665) (.leaf 78500 66217)) (.split (.leaf 80000 64897) (.leaf 81250 63823) (.leaf 79500 65333) (.leaf 80500 64465))) (.split (.leaf 84250 61337) (.leaf 87250 58974) (.leaf 82250 62980) (.leaf 84750 60935))) (.split (.leaf 73250 71126) (.split (.leaf 75000 69438) (.leaf 76000 68497) (.leaf 74000 70396) (.leaf 75000 69438)) (.leaf 72500 71867) (.split (.leaf 73250 71126) (.leaf 73750 70638) (.leaf 72500 71867) (.leaf 72750 71619))) (.split (.leaf 77000 67573) (.split (.leaf 80000 64897) (.leaf 82250 62980) (.leaf 78000 66665) (.leaf 79500 65333)) (.split (.split (.leaf 74750 69676) (.leaf 75000 69438) (.leaf 74000 70396) (.leaf 74250 70155)) (.split (.leaf 75500 68965) (.leaf 76000 68497) (.leaf 74500 69915) (.leaf 74750 69676)) (.leaf 73000 71372) (.split (.leaf 73750 70638) (.leaf 73750 70638) (.leaf 72750 71619) (.leaf 72750 71619))) (.leaf 75000 69438))) (.split (.split (.leaf 96750 52205) (.leaf 108500 45090) (.leaf 90500 56542) (.leaf 99750 50268)) (.leaf 144750 29187) (.leaf 82250 62980) (.leaf 104750 47228)))
theorem strip2_ok : checkTree (S_grid / 4) (S_grid / 2) 0 S_grid stripTree2 = true := by decide +kernel

def stripTree3 : CellTree := (.split (.split (.leaf 81500 63611) (.split (.leaf 98750 50904) (.split (.leaf 109250 44676) (.leaf 116750 40769) (.leaf 108500 45090) (.leaf 116250 41017)) (.leaf 98000 51387) (.split (.leaf 108000 45368) (.leaf 115500 41392) (.leaf 107000 45931) (.leaf 115000 41644))) (.leaf 81000 64036) (.split (.leaf 97000 52040) (.split (.leaf 106750 46073) (.split (.leaf 112250 43064) (.leaf 116250 41017) (.leaf 112250 43064) (.leaf 116250 41017)) (.leaf 106000 46502) (.split (.leaf 111750 43328) (.leaf 115500 41392) (.leaf 111750 43328) (.leaf 115500 41392))) (.leaf 96250 52537) (.split (.leaf 106000 46502) (.split (.leaf 111000 43727) (.leaf 115000 41644) (.leaf 110750 43861) (.split (.leaf 114000 42154) (.leaf 115500 41392) (.leaf 113250 42541) (.leaf 115500 41392))) (.leaf 105250 46936) (.split (.leaf 110750 43861) (.split (.leaf 113250 42541) (.leaf 115500 41392) (.leaf 113250 42541) (.leaf 115000 41644)) (.leaf 110250 44131) (.split (.leaf 113250 42541) (.leaf 115000 41644) (.leaf 113000 42671) (.leaf 115000 41644)))))) (.split (.split (.split (.split (.leaf 123750 37468) (.leaf 128250 35502) (.leaf 123000 37807) (.leaf 128250 35502)) (.split (.leaf 133750 33250) (.leaf 139000 31242) (.leaf 133500 33349) (.leaf 139000 31242)) (.split (.leaf 123000 37807) (.leaf 127750 35715) (.leaf 122250 38149) (.leaf 127250 35929)) (.split (.leaf 132500 33748) (.leaf 138250 31521) (.leaf 132500 33748) (.leaf 137750 31708))) (.split (.leaf 148500 27922) (.leaf 164500 23109) (.leaf 147500 28254) (.leaf 162500 23663)) (.split (.split (.leaf 122250 38149) (.leaf 126500 36253) (.leaf 122000 38264) (.leaf 126500 36253)) (.split (.leaf 131750 34051) (.leaf 137750 31708) (.leaf 131250 34254) (.leaf 137250 31897)) (.split (.split (.leaf 120500 38962) (.leaf 122250 38149) (.leaf 120500 38962) (.leaf 122250 38149)) (.leaf 125750 36580) (.split (.leaf 119750 39316) (.leaf 122250 38149) (.leaf 119750 39316) (.leaf 122000 38264)) (.split (.leaf 124500 37132) (.leaf 127250 35929) (.leaf 124500 37132) (.leaf 126500 36253))) (.split (.leaf 131250 34254) (.leaf 136500 32182) (.leaf 130750 34459) (.leaf 136500 32182))) (.split (.leaf 146250 28674) (.leaf 161500 23945) (.leaf 145750 28844) (.leaf 160250 24302))) (.split (.leaf 196250 15756) (.leaf 299500 2992) (.leaf 193000 16400) (.leaf 294250 3395)) (.split (.split (.split (.split (.leaf 119750 39316) (.leaf 122000 38264) (.leaf 119250 39554) (.leaf 121500 38495)) (.split (.leaf 124500 37132) (.leaf 126500 36253) (.leaf 123750 37468) (.leaf 126500 36253)) (.split (.leaf 119250 39554) (.leaf 121500 38495) (.leaf 119250 39554) (.leaf 121250 38611)) (.split (.leaf 123750 37468) (.leaf 125750 36580) (.leaf 123750 37468) (.leaf 125750 36580))) (.split (.leaf 130250 34665) (.leaf 135500 32566) (.leaf 129750 34872) (.leaf 135000 32760)) (.split (.split (.leaf 119250 39554) (.leaf 121250 38611) (.leaf 118500 39914) (.leaf 121250 38611)) (.split (.leaf 123000 37807) (.leaf 125750 36580) (.leaf 123000 37807) (.leaf 125750 36580)) (.split (.leaf 118500 39914) (.leaf 120500 38962) (.leaf 118500 39914) (.leaf 120500 38962)) (.split (.leaf 123000 37807) (.leaf 125000 36910) (.leaf 123000 37807) (.leaf 125000 36910))) (.split (.leaf 129250 35081) (.leaf 134500 32955) (.leaf 128750 35291) (.leaf 134250 33053))) (.leaf 150500 27270) (.split (.split (.leaf 119250 39554) (.split (.leaf 122250 38149) (.leaf 125000 36910) (.leaf 122250 38149) (.leaf 124500 37132)) (.leaf 118500 39914) (.leaf 123000 37807)) (.leaf 130750 34459) (.split (.split (.leaf 117500 40400) (.leaf 119750 39316) (.leaf 117500 40400) (.leaf 119250 39554)) (.leaf 123000 37807) (.split (.leaf 116750 40769) (.leaf 119250 39554) (.leaf 116750 40769) (.leaf 119250 39554)) (.leaf 122250 38149)) (.leaf 129750 34872)) (.leaf 148500 27922)) (.leaf 223250 11149)) (.split (.leaf 80500 64465) (.split (.leaf 95500 53039) (.split (.leaf 104750 47228) (.split (.leaf 110250 44131) (.split (.leaf 113000 42671) (.leaf 114750 41771) (.leaf 113000 42671) (.leaf 114750 41771)) (.leaf 109500 44539) (.split (.leaf 112250 43064) (.leaf 114250 42026) (.leaf 112250 43064) (.leaf 114000 42154))) (.leaf 104250 47522) (.split (.leaf 109250 44676) (.split (.leaf 112250 43064) (.leaf 114000 42154) (.leaf 111750 43328) (.leaf 114000 42154)) (.leaf 109250 44676) (.split (.leaf 111750 43328) (.leaf 113250 42541) (.leaf 111750 43328) (.leaf 113250 42541)))) (.leaf 94750 53547) (.split (.leaf 103500 47967) (.split (.leaf 108500 45090) (.leaf 112250 43064) (.leaf 108000 45368) (.leaf 111750 43328)) (.leaf 102750 48417) (.split (.leaf 108000 45368) (.leaf 111750 43328) (.leaf 107750 45508) (.leaf 111000 43727)))) (.leaf 80000 64897) (.split (.leaf 93500 54407) (.split (.leaf 102500 48568) (.split (.leaf 107000 45931) (.leaf 110750 43861) (.leaf 107000 45931) (.leaf 110250 44131)) (.split (.leaf 100250 49954) (.leaf 103500 47967) (.leaf 100250 49954) (.leaf 102750 48417)) (.leaf 108000 45368)) (.leaf 92750 54931) (.split (.split (.leaf 99750 50268) (.leaf 102750 48417) (.leaf 99500 50426) (.leaf 102500 48568)) (.split (.leaf 106000 46502) (.leaf 109250 44676) (.leaf 105500 46791) (.leaf 109250 44676)) (.split (.leaf 99500 50426) (.leaf 102000 48872) (.leaf 99000 50744) (.leaf 102000 48872)) (.split (.leaf 105250 46936) (.leaf 108500 45090) (.leaf 104750 47228) (.leaf 108000 45368))))) (.split (.split (.split (.split (.split (.leaf 116750 40769) (.leaf 118500 39914) (.leaf 116750 40769) (.leaf 118500 39914)) (.leaf 122000 38264) (.split (.leaf 116250 41017) (.leaf 118500 39914) (.leaf 116250 41017) (.leaf 118000 40156)) (.leaf 121500 38495)) (.leaf 128750 35291) (.split (.split (.leaf 116250 41017) (.leaf 118000 40156) (.leaf 115500 41392) (.leaf 118000 40156)) (.leaf 121250 38611) (.split (.leaf 115500 41392) (.leaf 117500 40400) (.leaf 115500 41392) (.leaf 117500 40400)) (.leaf 120500 38962)) (.leaf 128250 35502)) (.leaf 146250 28674) (.split (.split (.split (.leaf 115000 41644) (.leaf 117500 40400) (.leaf 115000 41644) (.leaf 116750 40769)) (.leaf 120500 38962) (.leaf 115500 41392) (.leaf 119750 39316)) (.leaf 127250 35929) (.split (.leaf 115000 41644) (.leaf 119250 39554) (.leaf 115000 41644) (.leaf 119250 39554)) (.leaf 125750 36580)) (.leaf 143750 29534)) (.leaf 215250 12388) (.split (.split (.split (.leaf 114750 41771) (.leaf 118500 39914) (.leaf 114000 42154) (.leaf 118000 40156)) (.leaf 125000 36910) (.split (.leaf 114000 42154) (.leaf 117500 40400) (.leaf 113250 42541) (.leaf 117500 40400)) (.leaf 123750 37468)) (.leaf 140750 30601) (.split (.leaf 114750 41771) (.leaf 123000 37807) (.leaf 114000 42154) (.leaf 122000 38264)) (.leaf 139000 31242)) (.leaf 207000 13772)))
theorem strip3_ok : checkTree (S_grid / 8) (S_grid / 4) 0 S_grid stripTree3 = true := by decide +kernel

def stripTree4 : CellTree := (.split (.split (.leaf 82750 62564) (.split (.leaf 101500 49178) (.leaf 117500 40400) (.leaf 101250 49332) (.leaf 116750 40769)) (.leaf 82750 62564) (.split (.leaf 101250 49332) (.leaf 116250 41017) (.leaf 100750 49642) (.leaf 115500 41392))) (.split (.split (.split (.leaf 132500 33748) (.leaf 143750 29534) (.leaf 131750 34051) (.leaf 143000 29797)) (.split (.leaf 157250 25180) (.leaf 174250 20577) (.leaf 156750 25329) (.leaf 174250 20577)) (.split (.leaf 131250 34254) (.leaf 143000 29797) (.leaf 131250 34254) (.leaf 142500 29974)) (.split (.leaf 156250 25479) (.leaf 172750 20949) (.leaf 155750 25630) (.leaf 172750 20949))) (.split (.leaf 209750 13298) (.leaf 320250 1563) (.leaf 208000 13598) (.leaf 316750 1787)) (.split (.split (.leaf 130750 34459) (.leaf 141750 30241) (.leaf 130250 34665) (.leaf 141750 30241)) (.split (.leaf 155250 25782) (.leaf 171250 21327) (.leaf 154750 25935) (.leaf 171250 21327)) (.split (.leaf 129750 34872) (.leaf 140750 30601) (.leaf 129750 34872) (.leaf 140750 30601)) (.split (.leaf 153750 26243) (.leaf 171250 21327) (.leaf 153750 26243) (.leaf 170000 21647))) (.split (.leaf 207000 13772) (.leaf 314750 1918) (.leaf 205500 14036) (.leaf 312500 2068))) (.split (.leaf 82250 62980) (.split (.leaf 100250 49954) (.leaf 115000 41644) (.leaf 99750 50268) (.leaf 114750 41771)) (.leaf 82250 62980) (.split (.leaf 99500 50426) (.leaf 114000 42154) (.leaf 99000 50744) (.leaf 113250 42541))) (.split (.split (.split (.leaf 128750 35291) (.leaf 140000 30874) (.leaf 128250 35502) (.leaf 140000 30874)) (.split (.leaf 152750 26555) (.leaf 169250 21841) (.leaf 152250 26712) (.leaf 169250 21841)) (.split (.leaf 128250 35502) (.leaf 139000 31242) (.leaf 127750 35715) (.leaf 139000 31242)) (.split (.leaf 152000 26791) (.leaf 168500 22037) (.leaf 151500 26950) (.leaf 167250 22367))) (.split (.leaf 203750 14349) (.leaf 310000 2238) (.leaf 202250 14622) (.leaf 307750 2394)) (.split (.split (.leaf 127250 35929) (.leaf 138250 31521) (.split (.leaf 125000 36910) (.leaf 129750 34872) (.leaf 124500 37132) (.leaf 129750 34872)) (.leaf 137750 31708)) (.split (.leaf 150500 27270) (.leaf 166750 22500) (.leaf 150500 27270) (.leaf 166250 22634)) (.split (.split (.leaf 124500 37132) (.leaf 129250 35081) (.leaf 124500 37132) (.leaf 129250 35081)) (.split (.leaf 134500 32955) (.leaf 140750 30601) (.leaf 134250 33053) (.leaf 140000 30874)) (.split (.leaf 123750 37468) (.leaf 128750 35291) (.leaf 123750 37468) (.leaf 128750 35291)) (.split (.leaf 134250 33053) (.leaf 140000 30874) (.leaf 133750 33250) (.leaf 140000 30874))) (.split (.leaf 149500 27594) (.leaf 165250 22904) (.leaf 149500 27594) (.leaf 165250 22904))) (.split (.leaf 200000 15039) (.leaf 305500 2553) (.leaf 198750 15275) (.leaf 302500 2770))))
theorem strip4_ok : checkTree (S_grid / 16) (S_grid / 8) 0 S_grid stripTree4 = true := by decide +kernel

def stripTree5 : CellTree := (.split (.split (.leaf 83500 61947) (.leaf 111000 43727) (.leaf 83250 62152) (.leaf 110750 43861)) (.split (.split (.leaf 141750 30241) (.leaf 171250 21327) (.leaf 140750 30601) (.leaf 170000 21647)) (.split (.leaf 218250 11912) (.leaf 331750 870) (.leaf 216500 12188) (.leaf 329750 986)) (.split (.leaf 140750 30601) (.leaf 169250 21841) (.leaf 140000 30874) (.leaf 169250 21841)) (.split (.leaf 216500 12188) (.leaf 328250 1074) (.leaf 215250 12388) (.leaf 328250 1074))) (.split (.leaf 83250 62152) (.leaf 110250 44131) (.leaf 82750 62564) (.leaf 109500 44539)) (.split (.split (.leaf 140000 30874) (.leaf 168500 22037) (.leaf 139000 31242) (.leaf 167250 22367)) (.split (.leaf 214250 12550) (.leaf 324750 1284) (.leaf 212500 12837) (.leaf 323750 1345)) (.split (.leaf 139000 31242) (.leaf 166750 22500) (.leaf 137750 31708) (.leaf 166250 22634)) (.split (.leaf 212500 12837) (.leaf 323750 1345) (.leaf 211500 13003) (.leaf 321250 1500))))
theorem strip5_ok : checkTree (S_grid / 32) (S_grid / 16) 0 S_grid stripTree5 = true := by decide +kernel

def stripTree6 : CellTree := (.split (.split (.leaf 83750 61743) (.leaf 113000 42671) (.leaf 83750 61743) (.leaf 113000 42671)) (.split (.split (.leaf 144250 29360) (.leaf 174250 20577) (.leaf 143750 29534) (.leaf 174250 20577)) (.split (.leaf 223250 11149) (.leaf 339500 438) (.leaf 223250 11149) (.leaf 339500 438)) (.split (.leaf 143750 29534) (.leaf 174250 20577) (.leaf 143000 29797) (.leaf 172750 20949)) (.split (.leaf 222250 11299) (.leaf 337500 547) (.leaf 221500 11412) (.leaf 336500 602))) (.split (.leaf 83750 61743) (.leaf 112250 43064) (.leaf 83500 61947) (.leaf 111750 43328)) (.split (.split (.leaf 143000 29797) (.leaf 172750 20949) (.leaf 143000 29797) (.leaf 172750 20949)) (.split (.leaf 220750 11526) (.leaf 336500 602) (.leaf 220000 11641) (.leaf 333500 770)) (.split (.leaf 142500 29974) (.leaf 171250 21327) (.leaf 141750 30241) (.leaf 171250 21327)) (.split (.leaf 219500 11718) (.leaf 333500 770) (.leaf 218750 11834) (.leaf 333500 770))))
theorem strip6_ok : checkTree (S_grid / 64) (S_grid / 32) 0 S_grid stripTree6 = true := by decide +kernel

def stripTree7 : CellTree := (.split (.leaf 98000 51387) (.leaf 198250 15370) (.leaf 97250 51876) (.leaf 197250 15562))
theorem strip7_ok : checkTree (S_grid / 128) (S_grid / 64) 0 S_grid stripTree7 = true := by decide +kernel

def stripTree8 : CellTree := (.split (.leaf 98000 51387) (.leaf 201250 14806) (.leaf 98000 51387) (.leaf 200000 15039))
theorem strip8_ok : checkTree (S_grid / 256) (S_grid / 128) 0 S_grid stripTree8 = true := by decide +kernel

def stripTree9 : CellTree := (.split (.leaf 98750 50904) (.split (.leaf 163250 23454) (.leaf 276750 4876) (.leaf 163250 23454) (.leaf 274750 5060)) (.leaf 98750 50904) (.leaf 202250 14622))
theorem strip9_ok : checkTree (S_grid / 512) (S_grid / 256) 0 S_grid stripTree9 = true := by decide +kernel

def stripTree10 : CellTree := (.split (.leaf 99000 50744) (.split (.leaf 165250 22904) (.leaf 279750 4606) (.leaf 165250 22904) (.leaf 278250 4740)) (.leaf 99000 50744) (.split (.leaf 164500 23109) (.leaf 278250 4740) (.leaf 164500 23109) (.leaf 276750 4876)))
theorem strip10_ok : checkTree (S_grid / 1024) (S_grid / 512) 0 S_grid stripTree10 = true := by decide +kernel

def stripTree11 : CellTree := (.split (.leaf 99500 50426) (.split (.leaf 166250 22634) (.leaf 282000 4408) (.leaf 166250 22634) (.leaf 282000 4408)) (.leaf 99500 50426) (.split (.leaf 165250 22904) (.leaf 279750 4606) (.leaf 165250 22904) (.leaf 279750 4606)))
theorem strip11_ok : checkTree (S_grid / 2048) (S_grid / 1024) 0 S_grid stripTree11 = true := by decide +kernel

def stripTree12 : CellTree := (.split (.leaf 99750 50268) (.split (.leaf 166750 22500) (.leaf 283500 4278) (.leaf 166750 22500) (.leaf 283500 4278)) (.leaf 99500 50426) (.split (.leaf 166750 22500) (.leaf 283500 4278) (.leaf 166250 22634) (.leaf 282000 4408)))
theorem strip12_ok : checkTree (S_grid / 4096) (S_grid / 2048) 0 S_grid stripTree12 = true := by decide +kernel

def stripTree13 : CellTree := (.split (.leaf 99750 50268) (.split (.leaf 168500 22037) (.leaf 285000 4150) (.leaf 167250 22367) (.leaf 285000 4150)) (.leaf 99750 50268) (.split (.leaf 167250 22367) (.leaf 285000 4150) (.leaf 167250 22367) (.leaf 283500 4278)))
theorem strip13_ok : checkTree (S_grid / 8192) (S_grid / 4096) 0 S_grid stripTree13 = true := by decide +kernel

def stripTree14 : CellTree := (.split (.leaf 100250 49954) (.split (.leaf 169250 21841) (.leaf 287500 3940) (.leaf 168500 22037) (.leaf 287500 3940)) (.leaf 99750 50268) (.split (.leaf 168500 22037) (.leaf 287500 3940) (.leaf 168500 22037) (.leaf 287500 3940)))
theorem strip14_ok : checkTree (S_grid / 16384) (S_grid / 8192) 0 S_grid stripTree14 = true := by decide +kernel

def stripTree15 : CellTree := (.split (.leaf 100250 49954) (.split (.leaf 169250 21841) (.leaf 289500 3775) (.leaf 169250 21841) (.leaf 289500 3775)) (.leaf 100250 49954) (.split (.leaf 169250 21841) (.leaf 289000 3816) (.leaf 169250 21841) (.leaf 289000 3816)))
theorem strip15_ok : checkTree (S_grid / 32768) (S_grid / 16384) 0 S_grid stripTree15 = true := by decide +kernel

def stripTree16 : CellTree := (.split (.leaf 100750 49642) (.split (.leaf 170000 21647) (.leaf 292250 3553) (.leaf 170000 21647) (.leaf 291500 3613)) (.leaf 100250 49954) (.split (.leaf 170000 21647) (.leaf 290250 3714) (.leaf 170000 21647) (.leaf 290250 3714)))
theorem strip16_ok : checkTree (S_grid / 65536) (S_grid / 32768) 0 S_grid stripTree16 = true := by decide +kernel

end SubtreeBudgetCert

end
