module

public import SubtreeBudgetNegLog

/-!
# `ImageCollisionCert`: Adaptive Dyadic Certificate for Depth-1 Image-Collision

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Defines the executable integer checker (`weightsOk`, `checkLeaf`, `checkTree`) and
verifies all 14 dyadic strips `[2^-k, 2^(1-k)] x [0, 1]` (`2 <= k <= 15`) via
`decide +kernel`.
-/

@[expose] public section

namespace ImageCollisionCert

open SubtreeBudgetNegLog

def M_wt : Nat := 100000
def K_scale : Nat := 10000

def entropyLo (x : Nat) : Int :=
  (x : Int) * (negLog x).1 + ((S_grid - x : Nat) : Int) * (negLog (S_grid - x)).1

def entropyHi (x : Nat) : Int :=
  (x : Int) * (negLog x).2 + ((S_grid - x : Nat) : Int) * (negLog (S_grid - x)).2

def tangentWith (x c : Nat) (nlHi : Int) : Int :=
  (x : Int) * (nlHi - (U_scale : Int)) + (c : Int) * (U_scale : Int)

def weightsOk (w0 w1 v0 v1 : Nat) : Bool :=
  if w0 == 0 || w1 == 0 || v0 == 0 || v1 == 0 then false
  else
    let A := w0 ^ 3 * v0 ^ 4
    let B := w1 ^ 3 * v1 ^ 4
    decide (M_wt ^ 7 * (A + B) * 10000 ^ 8 <= 2 * 9347 ^ 8 * A * B)

def derivedU (v0 v1 : Nat) : Nat :=
  if M_wt < v0 && M_wt < v1 then min v0 v1 - M_wt else 0

def derivedA (v0 v1 : Nat) : Nat :=
  let u := derivedU v0 v1
  if M_wt + u < v0 then v0 - M_wt - u else 0

def derivedB (v0 v1 : Nat) : Nat :=
  let u := derivedU v0 v1
  if M_wt + u < v1 then v1 - M_wt - u else 0

def ayVert (p z pc dc lc rc w0 w1 v0 v1 : Nat) (eP n_lc n_slc n_rc n_src n_dc : Int) : Int :=
  let _ := (w0, w1)
  let u := derivedU v0 v1
  let a := derivedA v0 v1
  let b := derivedB v0 v1
  let d := (p * z) / S_grid
  let l := p - d
  let r := p + d
  let tl := tangentWith l lc n_lc
  let tsl := tangentWith (S_grid - l) (S_grid - lc) n_slc
  let tr := tangentWith r rc n_rc
  let tsr := tangentWith (S_grid - r) (S_grid - rc) n_src
  let td := tangentWith d dc n_dc
  let ent : Int :=
    (76 * (M_wt : Int) * eP
      - 25 * ((M_wt + u : Nat) : Int) * (tl + tsr + 2 * td)
      - ((13 * v0 + 25 * a : Nat) : Int) * (tl + tsl)
      - ((13 * v1 + 25 * b : Nat) : Int) * (tr + tsr)
      + 50 * (u : Int) * (d : Int) * (ln2Bounds.1 : Int)) * (S_grid : Int)
  let poly : Int :=
    20 * (2 * (M_wt : Int) * ((pc : Int) * (2 * (p : Int) - (pc : Int)) - (S_grid : Int) * (p : Int))
      + (v0 : Int) * (l : Int) * ((S_grid - l : Nat) : Int)
      + (v1 : Int) * (r : Int) * ((S_grid - r : Nat) : Int)) * (U_scale : Int)
  ent + poly

def axLoVert (p z lc rc w0 w1 : Nat) : Int :=
  let d := (p * z) / S_grid
  let l := p - d
  let r := p + d
  2 * (M_wt : Int) * (p : Int) * ((S_grid - p : Nat) : Int)
    + (w0 : Int) * ((lc : Int) * (2 * (l : Int) - (lc : Int)) - (S_grid : Int) * (l : Int))
    + (w1 : Int) * ((rc : Int) * (2 * (r : Int) - (rc : Int)) - (S_grid : Int) * (r : Int))

def axHiVert (p z pc w0 w1 : Nat) : Int :=
  let d := (p * z) / S_grid
  let l := p - d
  let r := p + d
  2 * (M_wt : Int) * ((S_grid : Int) * (p : Int) - (pc : Int) * (2 * (p : Int) - (pc : Int)))
    - (w0 : Int) * (l : Int) * ((S_grid - l : Nat) : Int)
    - (w1 : Int) * (r : Int) * ((S_grid - r : Nat) : Int)

def checkVertDirect (p z pc dc lc rc w0 w1 v0 v1 : Nat)
    (eP n_lc n_slc n_rc n_src n_dc : Int) : Bool :=
  (p * z) % S_grid == 0 &&
  decide (0 <= axLoVert p z lc rc w0 w1) &&
  decide (0 <= ayVert p z pc dc lc rc w0 w1 v0 v1 eP n_lc n_slc n_rc n_src n_dc)

def checkVertComb (p z pc dc lc rc w0 w1 v0 v1 klo khi : Nat)
    (eP n_lc n_slc n_rc n_src n_dc : Int) : Bool :=
  let u := derivedU v0 v1
  let axLo := axLoVert p z lc rc w0 w1
  let axHi := axHiVert p z pc w0 w1
  let ay := ayVert p z pc dc lc rc w0 w1 v0 v1 eP n_lc n_slc n_rc n_src n_dc
  let xp : Int := (p : Int) * ((S_grid - p : Nat) : Int)
  (p * z) % S_grid == 0 &&
  decide (0 < 8 * (M_wt : Int) * xp + 3 * axLo) &&
  decide (0 <= 8 * (u : Int) * xp - 3 * axHi) &&
  decide (0 <= (K_scale : Int) * ay + 25 * (U_scale : Int) * (klo : Int) * axLo) &&
  decide (0 <= (K_scale : Int) * ay + 25 * (U_scale : Int) * (khi : Int) * axLo)

def checkLeaf (p0 p1 z0 z1 w0 w1 v0 v1 : Nat) : Bool :=
  if !weightsOk w0 w1 v0 v1 then false
  else
    let pc := (p0 + p1) / 2
    let zc := (z0 + z1) / 2
    if (pc * zc) % S_grid != 0 then false
    else
      let dc := (pc * zc) / S_grid
      let lc := pc - dc
      let rc := pc + dc
      if dc == 0 || lc == 0 || S_grid <= rc then false
      else
        let e0 := entropyLo p0
        let e1 := entropyLo p1
        let eh0 := entropyHi p0
        let n_lc := (negLog lc).2
        let n_slc := (negLog (S_grid - lc)).2
        let n_rc := (negLog rc).2
        let n_src := (negLog (S_grid - rc)).2
        let n_dc := (negLog dc).2
        let direct :=
          checkVertDirect p0 z0 pc dc lc rc w0 w1 v0 v1 e0 n_lc n_slc n_rc n_src n_dc &&
          checkVertDirect p0 z1 pc dc lc rc w0 w1 v0 v1 e0 n_lc n_slc n_rc n_src n_dc &&
          checkVertDirect p1 z0 pc dc lc rc w0 w1 v0 v1 e1 n_lc n_slc n_rc n_src n_dc &&
          checkVertDirect p1 z1 pc dc lc rc w0 w1 v0 v1 e1 n_lc n_slc n_rc n_src n_dc
        if direct then true
        else
          let u := derivedU v0 v1
          let numLo : Int :=
            3 * (38 * (S_grid : Int) * e1 - 25 * (p1 : Int) * (z1 : Int) * (ln2Bounds.2 : Int))
            - 60 * (p1 : Int) * ((S_grid - p0 : Nat) : Int) * (U_scale : Int)
          let denLo : Nat := 100 * p1 * (S_grid - p0) * U_scale
          let numHi : Int :=
            3 * (38 * (S_grid : Int) * eh0 - 25 * (p0 : Int) * (z0 : Int) * (ln2Bounds.1 : Int))
            - 60 * (p0 : Int) * ((S_grid - p1 : Nat) : Int) * (U_scale : Int)
          let denHi : Nat := 100 * p0 * (S_grid - p1) * U_scale
          if !(decide (4 * u < 3 * M_wt) && decide (0 <= numLo) && decide (0 <= numHi)) then false
          else
            let klo : Nat := (numLo.toNat * K_scale) / denLo
            let khi : Nat := (numHi.toNat * K_scale + denHi - 1) / denHi
            checkVertComb p0 z0 pc dc lc rc w0 w1 v0 v1 klo khi e0 n_lc n_slc n_rc n_src n_dc &&
            checkVertComb p0 z1 pc dc lc rc w0 w1 v0 v1 klo khi e0 n_lc n_slc n_rc n_src n_dc &&
            checkVertComb p1 z0 pc dc lc rc w0 w1 v0 v1 klo khi e1 n_lc n_slc n_rc n_src n_dc &&
            checkVertComb p1 z1 pc dc lc rc w0 w1 v0 v1 klo khi e1 n_lc n_slc n_rc n_src n_dc

inductive CellTree where
  | leaf (w0 w1 v0 v1 : Nat)
  | splitP (c0 c1 : CellTree)
  | splitZ (c0 c1 : CellTree)
  deriving Repr

def checkTree (p0 p1 z0 z1 : Nat) : CellTree -> Bool
  | .leaf w0 w1 v0 v1 => checkLeaf p0 p1 z0 z1 w0 w1 v0 v1
  | .splitP c0 c1 =>
      (p0 + p1) % 2 == 0 &&
      let pm := (p0 + p1) / 2
      checkTree p0 pm z0 z1 c0 && checkTree pm p1 z0 z1 c1
  | .splitZ c0 c1 =>
      (z0 + z1) % 2 == 0 &&
      let zm := (z0 + z1) / 2
      checkTree p0 p1 z0 zm c0 && checkTree p0 p1 zm z1 c1

def stripTree2 : CellTree :=
  (.splitZ (.splitZ (.splitP (.splitZ (.leaf 94712 93108 119997 119997) (.splitP (.leaf 101991 96232 115376 115376) (.leaf 102141 97587 114668 114668))) (.splitZ (.leaf 94919 94260 119340 119340) (.splitP (.splitZ (.leaf 100474 97983 115155 115155) (.leaf 104142 100483 112570 112570)) (.splitZ (.leaf 100608 99668 114347 114347) (.splitP (.leaf 104277 102260 111749 111749) (.leaf 105076 104349 110578 110578)))))) (.splitP (.splitZ (.splitP (.splitZ (.leaf 107558 98373 112314 112314) (.splitP (.leaf 111540 99257 110597 110597) (.splitZ (.leaf 110646 100052 110492 110492) (.leaf 113615 101615 108837 108837)))) (.splitZ (.splitP (.leaf 107734 99909 111524 111524) (.leaf 107857 101072 110948 110948)) (.splitP (.splitZ (.leaf 110804 101313 109851 109851) (.splitP (.leaf 112935 101925 108899 108899) (.leaf 113036 102672 108526 108526))) (.splitZ (.splitP (.leaf 110929 102353 109337 109337) (.leaf 111016 103099 108977 108977)) (.splitP (.splitZ (.leaf 112576 103182 108440 108440) (.leaf 114344 104325 107388 107388)) (.splitZ (.leaf 112679 103999 108047 108047) (.splitP (.leaf 113801 104396 107524 107524) (.leaf 113861 104844 107311 107311)))))))) (.splitP (.splitZ (.splitP (.splitZ (.splitP (.leaf 114790 99993 109274 109274) (.leaf 114895 100664 108915 108915)) (.splitP (.splitZ (.leaf 116541 100526 108523 108523) (.leaf 117754 100890 108017 108017)) (.splitZ (.leaf 116662 101249 108137 108137) (.splitP (.leaf 117853 101456 107714 107714) (.leaf 117920 101846 107507 107507))))) (.splitZ (.splitP (.leaf 115004 101371 108544 108544) (.splitZ (.leaf 114535 101889 108436 108436) (.leaf 116348 102914 107436 107436))) (.splitP (.splitZ (.splitP (.leaf 116756 101817 107838 107838) (.leaf 116820 102209 107634 107634)) (.splitP (.leaf 117989 102247 107296 107296) (.leaf 118060 102659 107082 107082))) (.splitZ (.splitP (.leaf 116885 102612 107426 107426) (.leaf 116952 103027 107214 107214)) (.splitP (.leaf 118132 103084 106863 106863) (.leaf 118206 103520 106640 106640)))))) (.splitP (.splitZ (.splitP (.splitZ (.splitP (.leaf 118971 101071 107609 107609) (.leaf 119042 101459 107400 107400)) (.splitP (.leaf 120262 101444 107096 107096) (.leaf 120339 101850 106877 106877))) (.splitZ (.splitP (.leaf 119114 101857 107187 107187) (.leaf 119188 102267 106970 106970)) (.splitP (.leaf 120419 102268 106653 106653) (.leaf 120500 102698 106426 106426)))) (.splitP (.splitZ (.splitP (.leaf 121598 101827 106577 106577) (.leaf 121683 102252 106348 106348)) (.leaf 123028 102440 105932 105932)) (.splitZ (.leaf 121265 102450 106354 106354) (.leaf 123218 103356 105442 105442)))) (.splitZ (.splitP (.splitZ (.splitP (.leaf 119264 102688 106748 106748) (.leaf 119342 103121 106523 106523)) (.splitP (.leaf 120583 103139 106194 106194) (.leaf 120668 103594 105957 105957))) (.splitZ (.splitP (.leaf 119421 103567 106293 106293) (.leaf 119503 104026 106059 106059)) (.leaf 120801 104302 105593 105593))) (.splitP (.leaf 122211 103667 105536 105536) (.leaf 122903 105090 104702 104702))))) (.splitZ (.splitP (.splitZ (.splitP (.splitZ (.leaf 114647 102656 108047 108047) (.splitP (.leaf 115801 102951 107575 107575) (.leaf 115865 103368 107366 107366))) (.splitZ (.splitP (.leaf 114735 103262 107745 107745) (.leaf 114795 103681 107538 107538)) (.splitP (.leaf 115930 103798 107152 107152) (.leaf 115997 104241 106934 106934)))) (.splitP (.splitZ (.splitP (.leaf 117021 103454 106997 106997) (.leaf 117092 103894 106777 106777)) (.splitP (.leaf 118282 103970 106412 106412) (.leaf 118361 104434 106180 106180))) (.splitZ (.splitP (.leaf 117164 104348 106552 106552) (.leaf 117239 104815 106322 106322)) (.splitP (.leaf 118441 104912 105943 105943) (.leaf 118524 105406 105701 105701))))) (.splitZ (.splitP (.splitZ (.splitP (.leaf 114857 104112 107327 107327) (.leaf 114920 104558 107112 107112)) (.splitP (.leaf 116066 104697 106712 106712) (.leaf 116137 105169 106484 106484))) (.splitZ (.splitP (.leaf 114986 105018 106892 106892) (.leaf 115053 105492 106667 106667)) (.splitP (.leaf 116210 105656 106252 106252) (.leaf 116285 106159 106014 106014)))) (.splitP (.splitZ (.splitP (.leaf 117316 105298 106087 106087) (.leaf 117395 105797 105847 105847)) (.leaf 118653 106177 105328 105328)) (.splitZ (.splitP (.leaf 117476 106312 105602 105602) (.leaf 117560 106846 105351 105351)) (.leaf 118835 107267 104811 104811))))) (.splitP (.splitZ (.splitP (.splitZ (.leaf 119093 104272 106055 106055) (.leaf 120986 105298 105091 105091)) (.leaf 120020 105640 105192 105192)) (.splitP (.leaf 123118 106163 104162 104162) (.leaf 123347 107310 103597 103597))) (.splitZ (.splitP (.leaf 120690 107159 104350 104350) (.leaf 120904 108343 103790 103790)) (.leaf 123722 109186 102701 102701)))))) (.splitZ (.splitP (.splitZ (.splitP (.splitZ (.leaf 106983 101755 110953 110953) (.leaf 109014 103003 109693 109693)) (.splitZ (.leaf 107105 103120 110319 110319) (.splitP (.leaf 109130 104165 109156 109156) (.leaf 109213 105006 108778 108778)))) (.splitP (.splitZ (.splitP (.leaf 111108 103891 108602 108602) (.splitZ (.leaf 110654 104389 108540 108540) (.leaf 112389 105674 107427 107427))) (.splitP (.splitZ (.splitP (.leaf 112761 104646 107741 107741) (.leaf 112817 105096 107532 107532)) (.splitP (.leaf 113944 105326 107078 107078) (.leaf 114572 106328 106461 106461))) (.splitZ (.splitP (.leaf 112875 105560 107317 107317) (.leaf 113521 106591 106683 106683)) (.splitP (.leaf 114051 106278 106644 106644) (.leaf 114118 106790 106412 106412))))) (.splitZ (.splitP (.splitZ (.leaf 110749 105261 108142 108142) (.splitP (.leaf 111843 105777 107563 107563) (.leaf 111930 106290 107324 107324))) (.splitZ (.splitP (.leaf 110824 105955 107832 107832) (.leaf 110876 106439 107618 107618)) (.splitP (.splitZ (.leaf 111670 106556 107302 107302) (.leaf 112244 106964 106946 106946)) (.splitZ (.leaf 111727 107065 107079 107079) (.leaf 112306 107491 106716 106716))))) (.splitP (.splitZ (.splitP (.splitZ (.leaf 112704 106345 107047 107047) (.leaf 113290 106731 106699 106699)) (.leaf 113636 107599 106237 106237)) (.splitP (.splitZ (.leaf 113886 107122 106349 106349) (.leaf 114493 107519 105997 105997)) (.splitZ (.leaf 113956 107663 106109 106109) (.leaf 114567 108078 105749 105749)))) (.splitZ (.splitP (.leaf 112570 107060 106800 106800) (.splitZ (.leaf 112895 107923 106350 106350) (.leaf 113494 108362 105981 105981))) (.splitP (.leaf 113795 107929 106054 106054) (.leaf 114412 109034 105422 105422))))))) (.splitZ (.splitP (.splitZ (.leaf 107237 104673 109626 109626) (.splitP (.splitZ (.leaf 108764 105488 108740 108740) (.leaf 109844 106331 108019 108019)) (.splitZ (.leaf 108850 106421 108337 108337) (.splitP (.leaf 109918 107078 107697 107697) (.leaf 109969 107599 107476 107476))))) (.splitZ (.splitP (.leaf 107346 105990 109059 109059) (.splitZ (.leaf 106901 106449 109048 109048) (.leaf 107953 107465 108261 108261))) (.splitP (.splitZ (.splitP (.leaf 108919 107168 108020 108020) (.leaf 108966 107690 107802 107802)) (.splitP (.splitZ (.leaf 109743 107895 107443 107443) (.leaf 110304 108391 107054 107054)) (.splitZ (.leaf 109796 108449 107213 107213) (.splitP (.leaf 110347 108820 106876 106876) (.leaf 110376 109114 106756 106756))))) (.splitZ (.splitP (.leaf 109015 108234 107578 107578) (.splitZ (.leaf 108790 108529 107550 107550) (.leaf 109345 109074 107143 107143))) (.splitP (.splitZ (.leaf 110417 109588 106566 106566) (.leaf 110982 110123 106168 106168)) (.splitZ (.splitP (.leaf 109894 109475 106795 106795) (.leaf 109924 109782 106672 106672)) (.leaf 109940 109650 106715 106715))))))) (.splitP (.splitZ (.splitP (.splitZ (.splitP (.leaf 111520 107509 106973 106973) (.splitZ (.leaf 110703 107237 107360 107360) (.leaf 111271 107686 106989 106989))) (.splitP (.splitZ (.leaf 111787 107594 106849 106849) (.leaf 112370 108038 106479 106479)) (.splitZ (.leaf 111848 108143 106614 106614) (.leaf 111885 108075 106628 106628)))) (.splitZ (.splitP (.splitZ (.leaf 110758 107768 107134 107134) (.leaf 111898 108789 106348 106348)) (.splitZ (.leaf 111384 108875 106492 106492) (.leaf 111392 108809 106514 106514))) (.splitP (.splitZ (.leaf 111912 108714 106372 106372) (.leaf 112504 109198 105986 105986)) (.splitZ (.leaf 111431 108773 106514 106514) (.leaf 112575 109814 105730 105730))))) (.splitP (.splitZ (.splitP (.splitZ (.leaf 112963 108489 106105 106105) (.leaf 113567 108948 105729 105729)) (.splitZ (.leaf 113033 109078 105855 105855) (.leaf 113642 109558 105470 105470))) (.splitP (.leaf 114493 109650 105158 105158) (.leaf 114576 110292 104887 104887))) (.splitZ (.splitP (.leaf 113412 109940 105401 105401) (.leaf 113492 110590 105132 105132)) (.leaf 114708 111306 104467 104467)))) (.splitZ (.splitP (.splitZ (.splitP (.splitZ (.leaf 111439 109448 106257 106257) (.leaf 110908 108868 106660 106660)) (.splitZ (.leaf 110937 109492 106416 106416) (.leaf 110979 109491 106402 106402))) (.splitP (.splitZ (.leaf 112047 109926 105868 105868) (.leaf 112649 110456 105466 105466)) (.leaf 111901 110334 105768 105768))) (.splitZ (.splitP (.splitZ (.splitP (.leaf 110985 109957 106227 106227) (.leaf 111018 110276 106099 106099)) (.leaf 111592 110675 105751 105751)) (.splitZ (.leaf 110531 110230 106290 106290) (.leaf 111665 111352 105482 105482))) (.splitP (.leaf 112499 111533 105126 105126) (.leaf 112581 112251 104843 104843)))) (.splitP (.splitZ (.leaf 113617 111618 104714 104714) (.leaf 114898 112764 103877 103877)) (.leaf 114445 113724 103692 103692)))))) (.splitP (.splitZ (.splitP (.splitZ (.splitP (.splitZ (.splitP (.leaf 115122 105983 106437 106437) (.leaf 114636 105976 106589 106589)) (.splitP (.leaf 116363 106680 105771 105771) (.leaf 116443 107219 105522 105522))) (.splitZ (.splitP (.leaf 114716 106505 106343 106343) (.leaf 115343 107562 105715 105715)) (.leaf 116062 107595 105482 105482))) (.splitP (.leaf 117308 107101 105317 105317) (.leaf 118552 109278 104064 104064))) (.splitZ (.splitP (.splitZ (.splitP (.leaf 115422 108126 105462 105462) (.leaf 115504 108713 105203 105203)) (.leaf 116747 109268 104603 104603)) (.splitZ (.leaf 115632 109635 104802 104802) (.leaf 116939 110567 104040 104040))) (.splitP (.leaf 118765 110597 103482 103482) (.leaf 118996 112026 102869 102869)))) (.splitP (.splitZ (.leaf 121255 110290 102900 102900) (.splitP (.leaf 123394 110613 102200 102200) (.leaf 127897 115951 99004 99004))) (.splitZ (.splitP (.leaf 121649 112479 101939 101939) (.leaf 125226 117172 99255 99255)) (.leaf 122467 113091 101482 101482)))) (.splitZ (.splitP (.splitZ (.splitP (.leaf 116475 111461 103846 103846) (.leaf 116687 112944 103236 103236)) (.splitP (.leaf 119246 113580 102222 102222) (.splitZ (.leaf 118790 114679 101968 101968) (.leaf 119428 115085 101632 101632)))) (.splitZ (.leaf 114035 112470 104269 104269) (.leaf 117396 115607 102082 102082))) (.splitP (.splitZ (.leaf 119891 114394 101738 101738) (.leaf 123851 117608 99480 99480)) (.leaf 120820 118676 100002 100002))))))) (.splitZ (.splitP (.splitZ (.splitP (.splitZ (.splitP (.splitZ (.splitP (.leaf 125210 103063 105122 105122) (.leaf 125426 104043 104597 104597)) (.leaf 128453 104463 103731 103731)) (.splitZ (.leaf 125775 105630 103770 103770) (.leaf 129002 106745 102537 102537))) (.splitP (.splitZ (.leaf 131866 105434 102564 102564) (.leaf 132716 104198 103006 103006)) (.splitZ (.leaf 129645 105588 102941 102941) (.leaf 134674 107824 100888 100888)))) (.splitZ (.splitP (.splitZ (.leaf 126297 108000 102581 102581) (.splitP (.leaf 123887 103985 104982 104982) (.leaf 128662 109099 101560 101560))) (.splitZ (.splitP (.leaf 121208 105207 105075 105075) (.leaf 124266 109023 102633 102633)) (.leaf 127926 110276 101225 101225))) (.splitP (.leaf 130356 107535 101886 101886) (.leaf 131984 111509 99806 99806)))) (.splitP (.splitZ (.splitP (.leaf 136933 104312 102187 102187) (.leaf 140072 108997 99370 99370)) (.splitP (.leaf 148267 107720 98724 98724) (.leaf 151086 112392 96113 96113))) (.splitZ (.splitP (.leaf 140322 111825 98053 98053) (.leaf 143020 117099 95387 95387)) (.leaf 148835 115387 95129 95129)))) (.splitZ (.splitP (.splitZ (.splitP (.leaf 124570 110640 101887 101887) (.leaf 126147 115126 99749 99749)) (.splitP (.leaf 133736 116110 97591 97591) (.leaf 133913 119993 96135 96135))) (.splitZ (.splitP (.splitZ (.leaf 126591 119585 98067 98067) (.leaf 131445 123463 95561 95561)) (.leaf 128097 125319 95859 95859)) (.leaf 134050 127401 93715 93715))) (.splitP (.splitZ (.leaf 140813 121033 94320 94320) (.leaf 155074 129098 89057 89057)) (.leaf 144709 134949 89177 89177)))) (.splitP (.splitZ (.splitP (.splitZ (.leaf 159060 110266 96115 96115) (.leaf 180041 115315 91689 91689)) (.leaf 166009 118170 91719 91719)) (.splitP (.leaf 218537 112263 91102 91102) (.leaf 238525 132253 81178 81178))) (.splitZ (.splitP (.leaf 165998 128800 87616 87616) (.leaf 184246 163978 75900 75900)) (.leaf 214364 144410 78103 78103)))))

theorem strip2_ok : checkTree 268435456 536870912 0 S_grid stripTree2 = true := by
  decide +kernel

def stripTree3 : CellTree :=
  (.splitZ (.splitZ (.splitP (.leaf 98196 93290 118374 118374) (.leaf 98302 93946 117996 117996)) (.splitP (.splitZ (.splitP (.leaf 108935 95077 113551 113551) (.leaf 109074 95856 113092 113092)) (.splitP (.splitZ (.leaf 115164 95975 111267 111267) (.splitP (.leaf 119834 96335 109898 109898) (.splitZ (.leaf 118723 96743 109937 109937) (.leaf 121248 97107 109138 109138)))) (.splitZ (.leaf 115835 97404 110314 110314) (.splitP (.splitZ (.leaf 118846 97330 109584 109584) (.splitP (.leaf 121353 97581 108851 108851) (.leaf 121424 97905 108657 108657))) (.splitZ (.leaf 118971 97941 109223 109223) (.splitP (.leaf 121496 98236 108460 108460) (.leaf 121569 98575 108261 108261))))))) (.splitZ (.splitP (.leaf 109209 96691 112614 112614) (.leaf 112542 100449 109713 109713)) (.splitP (.splitZ (.splitP (.leaf 115520 97842 110167 110167) (.leaf 115623 98425 109835 109835)) (.splitP (.splitZ (.leaf 119099 98579 108852 108852) (.splitP (.leaf 121643 98922 108058 108058) (.leaf 121718 99276 107852 107852))) (.splitZ (.splitP (.leaf 119196 99076 108566 108566) (.leaf 119262 99418 108372 108372)) (.splitP (.leaf 121794 99640 107644 107644) (.leaf 121871 100012 107431 107431))))) (.splitZ (.splitP (.splitZ (.leaf 114588 98745 109957 109957) (.leaf 116904 99332 109024 109024)) (.splitZ (.leaf 114688 99354 109621 109621) (.leaf 117021 100003 108654 108654))) (.splitP (.splitZ (.splitP (.leaf 119330 99767 108175 108175) (.leaf 119398 100126 107975 107975)) (.splitP (.leaf 121950 100393 107216 107216) (.leaf 122031 100784 106997 106997))) (.splitZ (.splitP (.leaf 119468 100493 107771 107771) (.leaf 119539 100870 107564 107564)) (.splitP (.leaf 122113 101186 106774 106774) (.leaf 122198 101598 106547 106547))))))))) (.splitZ (.splitP (.splitZ (.splitP (.splitZ (.splitP (.splitZ (.splitP (.leaf 123751 96671 108831 108831) (.leaf 123829 96994 108630 108630)) (.splitP (.leaf 127297 97526 107617 107617) (.leaf 126718 97361 107826 107826))) (.splitZ (.splitP (.leaf 123908 97323 108428 108428) (.leaf 123988 97658 108222 108222)) (.splitP (.leaf 126808 97714 107607 107607) (.leaf 126899 98075 107385 107385)))) (.splitP (.splitZ (.splitP (.splitZ (.leaf 128940 97286 107439 107439) (.leaf 130562 97474 107031 107031)) (.leaf 129239 97295 107377 107377)) (.splitP (.leaf 133132 97767 106409 106409) (.leaf 133246 98164 106159 106159))) (.splitZ (.splitP (.leaf 129945 98129 106767 106767) (.leaf 130049 98517 106527 106527)) (.leaf 133422 98777 105776 105776)))) (.splitZ (.splitP (.splitZ (.splitP (.leaf 124069 98001 108014 108014) (.leaf 124150 98352 107803 107803)) (.splitP (.leaf 126991 98445 107160 107160) (.leaf 127085 98823 106931 106931))) (.splitZ (.splitP (.leaf 124233 98710 107590 107590) (.leaf 124317 99077 107372 107372)) (.splitP (.leaf 127180 99209 106699 106699) (.leaf 127278 99606 106464 106464)))) (.splitP (.splitZ (.splitP (.leaf 130155 98914 106284 106284) (.leaf 130262 99321 106037 106037)) (.leaf 133665 99629 105252 105252)) (.splitZ (.leaf 130429 99950 105659 105659) (.leaf 133919 100526 104711 104711))))) (.splitP (.splitZ (.splitP (.leaf 138925 98619 104987 104987) (.leaf 139209 99517 104421 104421)) (.leaf 148373 100111 102831 102831)) (.splitZ (.leaf 136169 98428 105524 105524) (.splitP (.leaf 145978 99677 103387 103387) (.leaf 147566 101609 102065 102065))))) (.splitZ (.splitP (.splitZ (.splitP (.splitZ (.splitP (.leaf 124403 99452 107152 107152) (.leaf 124490 99837 106928 106928)) (.splitP (.leaf 127377 100012 106224 106224) (.leaf 127478 100428 105981 105981))) (.splitZ (.splitP (.leaf 124579 100232 106701 106701) (.leaf 124670 100636 106469 106469)) (.leaf 127635 101073 105609 105609))) (.splitP (.leaf 132383 101144 104650 104650) (.leaf 132644 102104 104092 104092))) (.splitZ (.splitP (.splitZ (.splitP (.leaf 124763 101051 106234 106234) (.leaf 124858 101477 105995 105995)) (.leaf 127853 101974 105097 105097)) (.splitZ (.leaf 123867 101208 106355 106355) (.leaf 128083 102927 104566 104566))) (.leaf 129690 101021 105224 105224))) (.splitP (.splitZ (.splitP (.leaf 140157 102513 102606 102606) (.leaf 137465 101383 103645 103645)) (.leaf 144780 101023 102764 102764)) (.splitZ (.splitP (.leaf 138065 102714 102830 102830) (.leaf 138719 104146 101973 101973)) (.leaf 148017 105282 100002 100002))))) (.splitP (.splitZ (.splitP (.splitZ (.leaf 154796 97719 103581 103581) (.leaf 173237 100195 100455 100455)) (.splitZ (.leaf 158336 101720 100782 100782) (.leaf 176219 103874 98006 98006))) (.splitP (.leaf 219395 100453 98148 98148) (.leaf 219147 102493 96818 96818))) (.splitZ (.splitP (.splitZ (.leaf 158541 103819 99555 99555) (.leaf 177102 106586 96391 96391)) (.leaf 165461 106547 97373 97373)) (.leaf 218865 106097 94588 94588)))))

theorem strip3_ok : checkTree 134217728 268435456 0 S_grid stripTree3 = true := by
  decide +kernel

def stripTree4 : CellTree :=
  (.splitZ (.splitZ (.leaf 98097 92721 118709 118709) (.splitP (.splitZ (.leaf 108618 93637 114438 114438) (.splitP (.leaf 116914 94012 111936 111936) (.leaf 117044 94497 111621 111621))) (.splitZ (.leaf 108786 94341 113996 113996) (.splitP (.splitZ (.leaf 114901 94774 112008 112008) (.leaf 119571 95221 110596 110596)) (.splitZ (.leaf 115008 95244 111714 111714) (.leaf 119703 95769 110250 110250)))))) (.splitZ (.splitP (.splitZ (.splitP (.splitZ (.splitP (.leaf 124494 94370 110035 110035) (.leaf 124581 94663 109840 109840)) (.splitP (.splitZ (.splitP (.leaf 128935 94577 109064 109064) (.leaf 128985 94736 108956 108956)) (.splitP (.splitZ (.leaf 131382 94732 108541 108541) (.splitP (.leaf 133093 94798 108217 108217) (.leaf 133121 94884 108159 108159))) (.splitZ (.leaf 131435 94898 108429 108429) (.leaf 133162 95012 108071 108071)))) (.splitZ (.splitP (.leaf 129034 94897 108849 108849) (.leaf 129083 95058 108741 108740)) (.splitP (.splitZ (.leaf 131488 95066 108316 108316) (.leaf 133217 95184 107955 107955)) (.leaf 133075 95784 107607 107607))))) (.splitZ (.splitP (.leaf 124666 94960 109644 109644) (.splitZ (.leaf 123360 95145 109803 109803) (.leaf 126192 95380 109088 109088))) (.splitP (.splitZ (.splitP (.leaf 129132 95221 108632 108632) (.leaf 129181 95385 108524 108524)) (.splitP (.leaf 132450 95468 107905 107905) (.leaf 132503 95642 107789 107789))) (.splitZ (.splitP (.leaf 129229 95550 108414 108414) (.leaf 129277 95717 108305 108305)) (.splitP (.leaf 132557 95817 107673 107673) (.leaf 132611 95994 107556 107556)))))) (.splitP (.splitZ (.splitP (.splitZ (.splitP (.splitZ (.splitP (.leaf 134900 94912 107859 107859) (.leaf 134929 94999 107799 107799)) (.splitP (.leaf 136798 95030 107497 107497) (.leaf 136828 95120 107435 107435))) (.splitZ (.splitP (.leaf 134958 95087 107739 107739) (.leaf 134987 95175 107679 107679)) (.leaf 136873 95256 107342 107342))) (.splitP (.leaf 139853 95266 106910 106910) (.leaf 139917 95454 106781 106781))) (.splitZ (.splitP (.splitZ (.leaf 135030 95308 107589 107589) (.leaf 136934 95438 107219 107219)) (.splitZ (.leaf 135087 95487 107469 107469) (.leaf 136994 95622 107094 107094))) (.splitP (.leaf 139982 95644 106652 106652) (.leaf 140047 95835 106522 106522)))) (.splitP (.leaf 146810 95794 105685 105685) (.leaf 146960 96205 105403 105403))) (.splitZ (.splitP (.splitZ (.splitP (.leaf 135447 95286 107539 107539) (.leaf 136147 95921 107036 107036)) (.leaf 140145 96126 106325 106325)) (.splitZ (.splitP (.leaf 136206 96107 106911 106911) (.leaf 136266 96295 106786 106786)) (.leaf 140277 96520 106061 106061))) (.splitP (.leaf 147112 96624 105117 105117) (.leaf 147268 97053 104827 104827))))) (.splitZ (.splitP (.splitZ (.splitP (.splitZ (.leaf 123439 95440 109611 109611) (.leaf 126280 95695 108883 108883)) (.splitZ (.leaf 123517 95740 109419 109419) (.leaf 126367 96016 108676 108676))) (.splitP (.splitZ (.splitP (.leaf 129326 95885 108195 108195) (.leaf 129374 96054 108084 108084)) (.splitP (.leaf 132664 96173 107438 107438) (.leaf 132718 96354 107320 107320))) (.splitZ (.splitP (.leaf 129423 96225 107973 107973) (.leaf 129471 96398 107862 107862)) (.splitP (.leaf 132772 96536 107201 107201) (.leaf 132827 96720 107081 107081))))) (.splitZ (.splitP (.splitZ (.leaf 123595 96045 109225 109225) (.splitP (.leaf 126432 96260 108519 108519) (.leaf 126475 96425 108414 108414))) (.splitZ (.leaf 123673 96355 109029 109029) (.splitP (.leaf 126519 96591 108309 108309) (.leaf 126563 96759 108203 108203)))) (.splitP (.splitZ (.leaf 129544 96660 107693 107693) (.splitP (.leaf 132881 96906 106961 106961) (.leaf 132936 97094 106840 106840))) (.splitZ (.splitP (.leaf 129618 96926 107523 107523) (.leaf 129667 97106 107409 107409)) (.leaf 133020 97379 106657 106657))))) (.splitP (.splitZ (.splitP (.splitZ (.leaf 136356 96580 106598 106598) (.leaf 140410 96923 105793 105793)) (.splitZ (.leaf 136477 96968 106343 106343) (.leaf 140546 97334 105521 105521))) (.leaf 147507 97716 104384 104384)) (.splitZ (.splitP (.leaf 138588 97556 105669 105669) (.leaf 138721 97974 105399 105399)) (.leaf 147839 98637 103778 103778))))) (.splitP (.splitZ (.splitP (.splitZ (.leaf 158610 96713 103866 103866) (.leaf 173109 96433 102930 102930)) (.splitZ (.leaf 158990 97646 103225 103225) (.leaf 173126 97197 102412 102412))) (.splitP (.splitZ (.leaf 197351 97879 102253 100481) (.leaf 249626 98967 105633 98108)) (.leaf 214874 97652 102593 99993))) (.splitZ (.leaf 161146 96082 104062 104062) (.leaf 217470 98749 100386 99269)))))

theorem strip4_ok : checkTree 67108864 134217728 0 S_grid stripTree4 = true := by
  decide +kernel

def stripTree5 : CellTree :=
  (.splitZ (.splitZ (.leaf 98018 92333 118945 118945) (.splitP (.splitZ (.leaf 108348 92762 115016 115016) (.leaf 116608 93051 112582 112582)) (.splitZ (.leaf 108469 93116 114777 114777) (.leaf 116771 93532 112255 112255)))) (.splitZ (.splitP (.splitZ (.splitP (.splitZ (.leaf 124108 93213 110827 110827) (.splitP (.leaf 130103 93392 109608 109608) (.leaf 130962 94126 108994 108994))) (.splitZ (.leaf 124213 93503 110626 110626) (.splitP (.splitZ (.leaf 128620 93635 109711 109711) (.leaf 131896 93793 109050 109050)) (.splitZ (.leaf 128675 93791 109602 109602) (.leaf 131955 93957 108936 108936))))) (.splitP (.splitZ (.splitP (.splitZ (.splitP (.leaf 135341 93583 108646 108646) (.leaf 135375 93669 108585 108585)) (.splitP (.splitZ (.splitP (.leaf 138266 93695 108151 108151) (.leaf 138283 93739 108119 108119)) (.leaf 140365 93813 107788 107788)) (.splitZ (.splitP (.leaf 138300 93783 108088 108088) (.leaf 138318 93827 108056 108056)) (.splitP (.leaf 140392 93881 107739 107739) (.leaf 140410 93926 107707 107707))))) (.splitZ (.splitP (.splitZ (.leaf 134478 93711 108694 108694) (.leaf 136361 93800 108354 108354)) (.splitZ (.leaf 134510 93796 108634 108634) (.leaf 136394 93887 108292 108292))) (.splitP (.leaf 139375 93943 107834 107834) (.splitZ (.splitP (.leaf 138369 93960 107962 107962) (.leaf 138385 94005 107930 107930)) (.splitP (.leaf 140462 94062 107610 107610) (.leaf 140479 94107 107578 107578)))))) (.splitP (.splitZ (.splitP (.splitZ (.leaf 142596 93926 107424 107424) (.leaf 144930 94024 107074 107074)) (.splitZ (.leaf 142615 94008 107368 107368) (.leaf 144967 94118 107006 107006))) (.leaf 148772 94250 106485 106485)) (.splitZ (.splitP (.splitZ (.leaf 142651 94100 107302 107302) (.leaf 145004 94213 106939 106939)) (.leaf 143846 94249 107054 107054)) (.leaf 148849 94444 106345 106345)))) (.splitZ (.splitP (.splitZ (.splitP (.splitZ (.leaf 134541 93881 108574 108574) (.leaf 136426 93973 108231 108231)) (.splitZ (.leaf 134573 93966 108514 108514) (.leaf 136458 94060 108170 108170))) (.splitP (.splitZ (.leaf 138410 94071 107883 107883) (.splitP (.leaf 140496 94153 107546 107546) (.leaf 140514 94198 107514 107514))) (.splitZ (.leaf 138443 94160 107820 107820) (.leaf 140539 94266 107465 107465)))) (.splitZ (.splitP (.splitZ (.leaf 134603 94051 108454 108454) (.leaf 136490 94147 108109 108109)) (.splitZ (.leaf 134634 94136 108395 108395) (.leaf 136521 94235 108048 108048))) (.splitP (.splitZ (.leaf 138476 94249 107758 107758) (.leaf 140573 94357 107401 107401)) (.splitZ (.leaf 138509 94339 107695 107695) (.leaf 140607 94449 107337 107337))))) (.splitP (.splitZ (.splitP (.leaf 143882 94343 106988 106988) (.leaf 143918 94437 106921 106921)) (.leaf 148926 94640 106206 106206)) (.splitZ (.splitP (.leaf 143954 94531 106854 106854) (.leaf 143989 94626 106787 106787)) (.leaf 149002 94837 106065 106065)))))) (.splitZ (.splitP (.splitZ (.leaf 124312 93791 110427 110427) (.splitP (.splitZ (.leaf 128729 93947 109494 109494) (.leaf 132728 94631 108381 108381)) (.splitZ (.leaf 128782 94104 109386 109386) (.splitP (.leaf 132055 94245 108736 108736) (.leaf 132083 94327 108679 108679))))) (.splitZ (.leaf 124405 94079 110231 110231) (.splitP (.splitZ (.leaf 128834 94261 109279 109279) (.splitP (.leaf 132111 94410 108622 108622) (.leaf 132139 94493 108565 108565))) (.splitZ (.leaf 128885 94419 109171 109171) (.splitP (.leaf 132166 94576 108508 108508) (.leaf 132194 94660 108451 108451)))))) (.splitP (.splitZ (.splitP (.splitZ (.splitP (.splitZ (.leaf 134664 94221 108335 108335) (.leaf 136553 94322 107986 107986)) (.splitZ (.leaf 134694 94307 108276 108276) (.leaf 136584 94410 107925 107925))) (.splitP (.splitZ (.leaf 138541 94428 107632 107632) (.leaf 140640 94540 107272 107272)) (.splitZ (.leaf 138574 94518 107569 107569) (.leaf 140674 94632 107208 107208)))) (.splitZ (.splitP (.splitZ (.leaf 134724 94392 108217 108217) (.leaf 136615 94497 107864 107864)) (.leaf 135688 94531 107981 107981)) (.splitP (.splitZ (.leaf 138606 94608 107507 107507) (.leaf 140707 94725 107143 107143)) (.splitZ (.leaf 138638 94698 107444 107444) (.leaf 140740 94817 107079 107079))))) (.splitP (.splitZ (.leaf 144042 94768 106687 106687) (.leaf 149079 95036 105925 105925)) (.splitZ (.leaf 144113 94960 106553 106553) (.leaf 149155 95237 105784 105784)))) (.splitZ (.splitP (.splitZ (.splitP (.leaf 135718 94618 107920 107920) (.leaf 135748 94706 107860 107860)) (.splitP (.leaf 139707 94849 107198 107198) (.leaf 139739 94941 107134 107134))) (.splitZ (.splitP (.leaf 135777 94794 107800 107800) (.leaf 135807 94882 107739 107739)) (.splitP (.leaf 139772 95033 107070 107070) (.leaf 139804 95126 107006 107006)))) (.splitP (.leaf 146625 95292 106034 106034) (.leaf 146699 95491 105895 105895)))))) (.splitP (.splitZ (.splitP (.splitZ (.splitP (.leaf 157777 94663 105317 105317) (.leaf 157862 94869 105168 105168)) (.leaf 171008 95764 105482 103205)) (.splitZ (.leaf 157990 95182 104944 104944) (.leaf 172488 96104 104367 103001))) (.leaf 204258 94839 109618 101979)) (.splitZ (.splitP (.leaf 165585 95973 103778 103778) (.leaf 165779 96428 103456 103456)) (.splitP (.leaf 208234 95816 107215 101257) (.leaf 210743 96552 105746 100717))))))

theorem strip5_ok : checkTree 33554432 67108864 0 S_grid stripTree5 = true := by
  decide +kernel

def stripTree6 : CellTree :=
  (.splitZ (.splitZ (.leaf 97967 92139 119068 119068) (.splitP (.leaf 112039 92339 114191 114191) (.leaf 112146 92570 114025 114025))) (.splitZ (.splitP (.splitZ (.splitP (.splitZ (.leaf 123820 92540 111310 111310) (.leaf 129823 92737 110079 110079)) (.splitZ (.leaf 123893 92695 111197 111197) (.leaf 129901 92904 109957 109957))) (.splitP (.splitZ (.splitP (.splitZ (.leaf 135043 92887 109150 109150) (.leaf 138998 93042 108485 108485)) (.splitZ (.leaf 135085 92976 109085 109085) (.splitP (.leaf 139030 93111 108435 108435) (.leaf 139051 93157 108401 108401)))) (.splitP (.splitZ (.splitP (.leaf 143408 93198 107815 107815) (.leaf 143430 93245 107780 107780)) (.splitP (.leaf 147741 93510 107587 106980) (.leaf 147963 93527 107406 106980))) (.splitZ (.splitP (.leaf 143451 93292 107746 107746) (.leaf 143473 93340 107711 107711)) (.splitP (.leaf 148176 93546 107232 106978) (.leaf 148381 93565 107064 106976))))) (.splitZ (.splitP (.splitZ (.leaf 135125 93064 109020 109020) (.splitP (.leaf 139071 93202 108368 108368) (.leaf 139091 93248 108335 108335))) (.splitZ (.leaf 135164 93152 108957 108957) (.splitP (.leaf 139111 93293 108302 108302) (.leaf 139130 93338 108269 108269)))) (.splitP (.splitZ (.splitP (.leaf 143493 93386 107677 107677) (.leaf 143514 93433 107642 107642)) (.splitP (.leaf 148500 93598 106958 106958) (.leaf 148521 93646 106922 106922))) (.splitZ (.splitP (.leaf 143534 93480 107608 107608) (.leaf 143554 93527 107574 107574)) (.leaf 148552 93719 106870 106870)))))) (.splitZ (.splitP (.splitZ (.leaf 123960 92846 111088 111088) (.leaf 129972 93069 109838 109838)) (.splitZ (.leaf 124022 92994 110982 110982) (.leaf 130039 93231 109722 109722))) (.splitP (.splitZ (.splitP (.splitZ (.leaf 135201 93239 108894 108894) (.splitP (.leaf 139150 93383 108236 108236) (.leaf 139169 93428 108204 108204))) (.splitZ (.leaf 135237 93325 108831 108831) (.splitP (.leaf 139188 93473 108171 108171) (.leaf 139188 93506 108149 108149)))) (.splitP (.splitZ (.splitP (.leaf 143574 93573 107540 107540) (.leaf 143594 93620 107507 107507)) (.leaf 148593 93815 106799 106799)) (.splitZ (.splitP (.leaf 143613 93666 107473 107473) (.leaf 143633 93713 107439 107439)) (.leaf 148634 93912 106729 106729)))) (.splitZ (.splitP (.splitZ (.leaf 135273 93412 108769 108769) (.splitP (.leaf 139937 94041 107694 107694) (.splitZ (.leaf 138213 93562 108246 108246) (.leaf 140302 93655 107901 107901)))) (.splitZ (.leaf 135307 93498 108708 108708) (.splitP (.splitZ (.leaf 138230 93606 108214 108214) (.leaf 140320 93700 107869 107869)) (.leaf 139279 93697 108010 108010)))) (.splitP (.splitZ (.splitP (.leaf 142952 93303 107799 107799) (.leaf 142972 93350 107765 107765)) (.leaf 148674 94008 106659 106659)) (.splitZ (.splitP (.splitZ (.leaf 142533 93800 107517 107517) (.leaf 144883 93907 107158 107158)) (.splitZ (.leaf 142551 93846 107484 107484) (.leaf 144902 93954 107124 107124))) (.leaf 148713 94105 106590 106590))))))) (.splitP (.splitZ (.splitP (.splitZ (.splitP (.leaf 154379 94181 108027 105518) (.leaf 154883 94226 107631 105508)) (.leaf 166539 95129 108794 103542)) (.splitZ (.splitP (.leaf 155350 94274 107262 105493) (.leaf 155786 94326 106916 105474)) (.leaf 167738 95250 107911 103488))) (.splitP (.leaf 194694 93243 115600 103157) (.leaf 196806 93511 114253 102962))) (.splitZ (.splitP (.splitZ (.leaf 156393 94410 106434 105440) (.leaf 168793 95384 107131 103419)) (.splitZ (.leaf 157127 94531 105845 105384) (.leaf 169740 95529 106429 103340))) (.leaf 199582 93933 112505 102651)))))

theorem strip6_ok : checkTree 16777216 33554432 0 S_grid stripTree6 = true := by
  decide +kernel

def stripTree7 : CellTree :=
  (.splitZ (.splitZ (.leaf 97928 92033 119141 119141) (.leaf 111899 92084 114381 114381)) (.splitZ (.splitP (.splitZ (.leaf 127752 93189 110151 110151) (.splitP (.splitZ (.leaf 136771 92584 109102 109102) (.splitP (.leaf 143721 93218 109187 107391) (.leaf 144055 93219 108916 107410))) (.splitZ (.splitP (.leaf 136813 92658 109046 109046) (.leaf 136839 92706 109010 109010)) (.splitP (.leaf 144364 93223 108664 107426) (.leaf 144653 93230 108429 107439))))) (.splitZ (.leaf 126615 92463 110825 110825) (.splitP (.splitZ (.splitP (.leaf 136864 92754 108975 108975) (.leaf 136889 92801 108940 108940)) (.splitP (.leaf 144924 93238 108208 107449) (.leaf 145180 93249 107999 107457))) (.splitZ (.splitP (.leaf 136912 92847 108905 108905) (.leaf 136935 92893 108871 108871)) (.splitP (.leaf 145422 93261 107800 107463) (.leaf 145652 93275 107611 107467)))))) (.splitP (.splitZ (.splitP (.splitZ (.splitP (.leaf 151573 94064 110217 105481) (.leaf 151987 94069 109895 105495)) (.leaf 162910 94940 111457 103577)) (.splitZ (.splitP (.leaf 152370 94077 109597 105506) (.leaf 152729 94088 109318 105514)) (.leaf 163885 94968 110742 103585))) (.splitP (.splitZ (.leaf 179523 95163 114548 102172) (.leaf 222327 96314 121415 99910)) (.splitZ (.leaf 180732 95163 113704 102195) (.leaf 224293 96343 120258 99899)))) (.splitZ (.splitP (.splitZ (.splitP (.leaf 153066 94101 109055 105519) (.leaf 153383 94116 108807 105522)) (.leaf 164742 95005 110113 103582)) (.splitZ (.splitP (.leaf 153685 94133 108571 105523) (.leaf 153972 94151 108346 105522)) (.leaf 165511 95050 109549 103570))) (.splitP (.splitZ (.leaf 181787 95172 112968 102209) (.leaf 226020 96382 119248 99878)) (.splitZ (.leaf 182728 95189 112310 102214) (.leaf 227568 96429 118347 99851)))))))

theorem strip7_ok : checkTree 8388608 16777216 0 S_grid stripTree7 = true := by
  decide +kernel

def stripTree8 : CellTree :=
  (.splitZ (.splitZ (.leaf 97897 91969 119187 119187) (.leaf 111742 91853 114563 114563)) (.splitZ (.splitP (.splitZ (.leaf 126346 92035 111152 111152) (.splitP (.splitZ (.leaf 136327 92404 109517 109215) (.leaf 141994 93262 110583 107254)) (.splitZ (.leaf 136656 92401 109242 109242) (.leaf 142507 93241 110169 107300)))) (.splitZ (.leaf 126422 92141 111069 111069) (.splitP (.splitZ (.leaf 136692 92456 109200 109200) (.leaf 142956 93228 109806 107337)) (.splitZ (.leaf 136725 92508 109160 109160) (.leaf 143357 93221 109482 107367))))) (.splitP (.splitZ (.splitP (.splitZ (.leaf 149440 94092 111876 105367) (.leaf 159947 94939 113642 103493)) (.splitZ (.leaf 150073 94075 111384 105407) (.leaf 160745 94928 113052 103524))) (.splitP (.splitZ (.leaf 176978 95867 116571 101545) (.leaf 216347 96312 125001 99880)) (.splitZ (.leaf 178039 95865 115843 101563) (.leaf 217959 96301 124024 99897)))) (.splitZ (.splitP (.splitZ (.leaf 150627 94066 110953 105438) (.leaf 161445 94925 112535 103546)) (.splitZ (.leaf 151123 94063 110567 105462) (.leaf 162072 94927 112073 103562))) (.splitP (.splitZ (.leaf 178331 95528 115517 101847) (.leaf 219372 96298 123174 99906)) (.splitZ (.leaf 178478 95173 115278 102145) (.leaf 220638 96301 122418 99911)))))))

theorem strip8_ok : checkTree 4194304 8388608 0 S_grid stripTree8 = true := by
  decide +kernel

def stripTree9 : CellTree :=
  (.splitZ (.splitZ (.leaf 97871 91928 119220 119220) (.leaf 111615 91697 114692 114692)) (.splitZ (.splitP (.splitZ (.leaf 126215 91875 111281 111281) (.splitP (.splitZ (.leaf 135035 92502 110588 109042) (.leaf 140420 93358 111854 107090)) (.splitZ (.leaf 135386 92472 110298 109092) (.leaf 140847 93327 111510 107138)))) (.splitZ (.leaf 126275 91944 111225 111225) (.splitP (.splitZ (.leaf 135691 92448 110044 109134) (.leaf 141219 93303 111209 107177)) (.splitZ (.leaf 135964 92428 109818 109169) (.leaf 141552 93284 110940 107212))))) (.splitP (.splitZ (.splitP (.splitZ (.leaf 147504 94181 113389 105218) (.leaf 157508 95015 115461 103367)) (.splitZ (.leaf 148028 94152 112978 105262) (.leaf 158168 94989 114967 103405))) (.leaf 184079 94394 123347 102058)) (.splitZ (.splitP (.splitZ (.leaf 148486 94130 112620 105298) (.leaf 158744 94969 114536 103436)) (.splitZ (.leaf 148895 94112 112301 105329) (.leaf 159260 94955 114152 103461))) (.leaf 185973 94415 122062 102059)))))

theorem strip9_ok : checkTree 2097152 4194304 0 S_grid stripTree9 = true := by
  decide +kernel

def stripTree10 : CellTree :=
  (.splitZ (.leaf 104171 91699 116974 116974) (.splitZ (.splitP (.splitZ (.leaf 126109 91767 111372 111372) (.splitP (.leaf 136370 93046 112176 107891) (.leaf 136693 93014 111909 107936))) (.splitZ (.leaf 126158 91815 111331 111331) (.splitP (.leaf 136975 92987 111678 107975) (.leaf 137227 92965 111471 108009)))) (.splitP (.splitZ (.splitP (.leaf 150216 94699 115723 104152) (.leaf 150705 94668 115343 104192)) (.splitP (.leaf 180246 94407 126010 102012) (.leaf 181132 94398 125386 102027))) (.splitZ (.splitP (.leaf 151131 94642 115013 104226) (.leaf 151511 94620 114719 104256)) (.leaf 182262 94392 124598 102042)))))

theorem strip10_ok : checkTree 1048576 2097152 0 S_grid stripTree10 = true := by
  decide +kernel

def stripTree11 : CellTree :=
  (.splitZ (.leaf 104107 91634 117033 117033) (.splitZ (.splitP (.splitZ (.leaf 126022 91688 111440 111440) (.leaf 135871 93386 112661 107550)) (.splitZ (.leaf 126062 91723 111409 111409) (.leaf 135986 93085 112492 107836))) (.splitP (.splitZ (.splitP (.leaf 148704 94806 116909 104020) (.leaf 149116 94775 116585 104057)) (.splitP (.leaf 177516 94449 127964 101953) (.leaf 178258 94435 127428 101971))) (.splitZ (.leaf 149638 94738 116175 104102) (.leaf 179200 94420 126752 101992)))))

theorem strip11_ok : checkTree 524288 1048576 0 S_grid stripTree11 = true := by
  decide +kernel

def stripTree12 : CellTree :=
  (.splitZ (.leaf 104053 91582 117082 117082) (.splitZ (.splitP (.splitZ (.leaf 125950 91627 111493 111493) (.leaf 134634 93236 113614 107635)) (.splitZ (.leaf 125983 91655 111469 111469) (.leaf 135041 93189 113275 107696))) (.splitP (.splitZ (.leaf 146398 94117 118510 104558) (.splitP (.leaf 175209 94501 129657 101891) (.leaf 175839 94485 129191 101909))) (.splitZ (.leaf 148214 94843 117297 103975) (.leaf 176636 94467 128605 101931)))))

theorem strip12_ok : checkTree 262144 524288 0 S_grid stripTree12 = true := by
  decide +kernel

def stripTree13 : CellTree :=
  (.splitZ (.leaf 104006 91539 117122 117122) (.splitZ (.splitP (.splitZ (.leaf 125888 91578 111536 111536) (.leaf 133886 93326 114243 107519)) (.splitZ (.leaf 125917 91601 111516 111516) (.leaf 134235 93284 113949 107573))) (.splitP (.splitZ (.leaf 146475 94983 118690 103811) (.splitP (.splitZ (.leaf 157788 91923 129423 104625) (.leaf 198373 96788 136664 99429)) (.leaf 173777 94538 130729 101848))) (.splitZ (.leaf 147001 94939 118266 103861) (.splitP (.leaf 174246 94525 130376 101863) (.leaf 174661 94514 130066 101875))))))

theorem strip13_ok : checkTree 131072 262144 0 S_grid stripTree13 = true := by
  decide +kernel

def stripTree14 : CellTree :=
  (.splitZ (.leaf 103966 91503 117156 117156) (.splitZ (.splitP (.splitZ (.leaf 125835 91538 111573 111573) (.leaf 133238 93405 114790 107418)) (.splitZ (.leaf 125860 91557 111556 111556) (.leaf 133541 93368 114533 107466))) (.splitP (.splitZ (.leaf 145501 95065 119483 103717) (.splitP (.splitZ (.leaf 156417 91985 130559 104553) (.leaf 196176 96868 138215 99358)) (.splitZ (.leaf 156794 91968 130244 104573) (.leaf 196781 96846 137785 99378)))) (.splitZ (.leaf 145957 95026 119111 103761) (.splitP (.splitZ (.leaf 157120 91953 129974 104590) (.leaf 197304 96827 137415 99395)) (.leaf 172764 94566 131498 101817))))))

theorem strip14_ok : checkTree 65536 131072 0 S_grid stripTree14 = true := by
  decide +kernel

def stripTree15 : CellTree :=
  (.splitZ (.leaf 103931 91472 117186 117186) (.splitZ (.splitP (.splitZ (.leaf 125603 91556 111770 111540) (.leaf 132673 93475 115272 107330)) (.splitZ (.leaf 125784 91527 111613 111580) (.leaf 132938 93442 115046 107371))) (.splitP (.splitZ (.leaf 144651 95137 120182 103634) (.splitP (.splitZ (.splitP (.leaf 166560 98828 124808 99058) (.leaf 155309 92037 131491 104493)) (.leaf 194252 96939 139601 99295)) (.splitZ (.leaf 155551 92026 131286 104506) (.leaf 194784 96919 139215 99313)))) (.splitZ (.leaf 145050 95103 119853 103673) (.splitP (.splitZ (.leaf 155836 92012 131046 104521) (.leaf 195242 96902 138885 99327)) (.splitZ (.leaf 156087 92001 130835 104535) (.leaf 195645 96888 138595 99341)))))))

theorem strip15_ok : checkTree 32768 65536 0 S_grid stripTree15 = true := by
  decide +kernel

end ImageCollisionCert

end
